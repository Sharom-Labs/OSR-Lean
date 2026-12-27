module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.LinearCombinationArctan

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.7 #23: rewriting as another integral. -/
theorem rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions
      rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result
      rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  have hv1 : b = -c ^ 2 := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹) ^ 2 = 0 ∨
    P.powDefined (1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + (-c ^ 2) * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbe.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbf0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbci h1
  generalize P.pow (I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)) m = W1 at *
  generalize I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + (-c ^ 2) * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hfa1 : 1 + (c * t * z2⁻¹) ^ 2 = 1 + (c * t) ^ 2 * z2⁻¹ ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (c * t) ^ 2 * z2⁻¹ ^ 2 = zW at *
  field_simp
  grind

/-- 5.3.7 #22: closed form. -/
theorem rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions
      rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hv1 : b = -c ^ 2 := by linear_combination he1
  subst hv1
  clear he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹)⁻¹ ^ 2 = 0 ∨
    P.powDefined (1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.arctan ((c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹)⁻¹))
    (m + 1) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => I.arctan ((c * v *
    (I.root (a + (-c ^ 2) * v ^ 2) 2)⁻¹)⁻¹)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => (c * v * (I.root (a + (-c ^ 2) * v ^ 2) 2)⁻¹)⁻¹)
    (atc.arctan _ hbd.self_of_nhds) ((((hasDerivAt_id' t).const_mul _).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => a + (-c ^ 2) * v ^ 2) (ic.root _ hba.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbb0)).fun_inv
    (by grind)))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹)) (m + 1) = P.pow
    (I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹)) m *
    (I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbe0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbdi hd1 hp1
  generalize P.pow (I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹)) (m + 1) = W1 at *
  generalize P.pow (I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹)) m = W2 at *
  generalize I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + (-c ^ 2) * t ^ 2) 2 = z2 at *
  have hbcc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbcc0
  generalize hz11 : 1 + (c * t * z2⁻¹)⁻¹ ^ 2 = z11 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz11
  grind

/-- 5.3.7 #24: rewriting as another integral. -/
theorem rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions
      rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result
      rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  have hv1 : b = -c ^ 2 := by linear_combination he1
  subst hv1
  clear he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹)⁻¹ ^ 2 = 0 ∨
    P.powDefined (1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne_zero_of_root_ne_zero hbf.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + (-c ^ 2) * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbf.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbg0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg hbdi h1
  generalize P.pow (I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹)) m = W1 at *
  generalize I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + (-c ^ 2) * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hbcc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbcc0
  generalize hz11 : 1 + (c * t * z2⁻¹)⁻¹ ^ 2 = z11 at *
  field_simp
  subst hz11
  grind

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : ArctanLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.conditions rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.body rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.result rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "s" = s, env "w" = w at *
  obtain ⟨hs, rfl, -⟩ := hc
  refine ⟨(L.half v s hs).1, ?_⟩
  rw [(L.half v s hs).2]
  ring

theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_real : rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .real := rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_of_laws ArctanLaws.real

end

end OSR.Rubi
