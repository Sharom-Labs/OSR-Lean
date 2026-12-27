module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_11.ProofsRule014XPowerTimesBinomialPowerTimesCoshReduction
public import OSR.Rubi.Chapter06.Section06_01_11.ProofsRules012To013OfXPowerAndBinomialPower
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Raise the binomial power by one, retaining its derivative coefficient and the scale-splitting guard. -/
def rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor : CalculusRule := { rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate with
  id := "integration.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor.conditions
      rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor.body rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor.result
      rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor_holds_real : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor.HoldsForAllExponents .real :=
  rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor_holds_complex : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- Raise the binomial power by one, retaining its derivative coefficient and the scale-splitting guard. -/
def rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor : CalculusRule := { rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate with
  id := "integration.rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor.conditions
      rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor.body rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor.result
      rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor, rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor_holds_real : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor.HoldsForAllExponents .real :=
  rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor_holds_complex : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

private theorem real_scale_guard {e x m n : ℝ} (hm : m + -n + 1 = 0)
    (hx : PowerExtension.real.powDefined x n) (hex : PowerExtension.real.powDefined (e * x) m) :
    (∃ k : ℤ, FieldInterpretation.real.toInt? n = some k) ∨ 0 < e := by
  rcases hx with hx | ⟨_, k, hk⟩
  · rcases hex with hex | ⟨_, k, hk⟩
    · exact Or.inr (pos_of_mul_pos_left hex hx.le)
    · refine Or.inl ⟨k + 1, (FieldInterpretation.real.toInt?_eq _ _).2 ?_⟩
      push_cast
      linear_combination -hm + hk
  · exact Or.inl ⟨k, (FieldInterpretation.real.toInt?_eq _ _).2 hk⟩

/-- On the real domain, definedness of the original powers already permits splitting the scale. -/
def rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisorInRealDomain : CalculusRule := { rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor with
  id := "integration.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisorInRealDomain"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisorInRealDomain_holds_real : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisorInRealDomain.HoldsForAllExponents .real := by
  intro env hcs x hF
  apply rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor_holds_real env _ x hF
  simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisorInRealDomain, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionWithPowerShiftDivisor, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  obtain ⟨heq, hne⟩ := hcs
  exact ⟨heq, real_scale_guard heq hF.1.2.1.self_of_nhds hF.1.1.self_of_nhds, hne⟩

/-- On the real domain, definedness of the original powers already permits splitting the scale. -/
def rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisorInRealDomain : CalculusRule := { rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor with
  id := "integration.rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisorInRealDomain"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisorInRealDomain_holds_real : rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisorInRealDomain.HoldsForAllExponents .real := by
  intro env hcs x hF
  apply rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor_holds_real env _ x hF
  simp [rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisorInRealDomain, rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionWithPowerShiftDivisor, rubi06_01_11Rule014XPowerTimesBinomialPowerTimesCoshReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  obtain ⟨heq, hne⟩ := hcs
  exact ⟨heq, real_scale_guard heq hF.1.2.1.self_of_nhds hF.1.1.self_of_nhds, hne⟩

end OSR.Rubi
