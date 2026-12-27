module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule012PowerOfQuadraticBinomialInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule016PowerOfQuadraticBinomialInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #2: the power order is a selection test, not a condition of the identity. -/
def rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionNondegenerate with
    id := "integration.rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result
      rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hb1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p / (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind


theorem rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule002PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #5: the power order is a selection test, not a condition of the identity. -/
def rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate with
    id := "integration.rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result
      rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p * (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : a + b = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind


theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #12: the power order is a selection test, not a condition of the identity. -/
def rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionNondegenerate with
    id := "integration.rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "p")) (.int 0)] }

theorem rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.body rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.result
      rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hd2.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p / (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-2)) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p / (a + b * (I.sin (e + f * t)) ^ 2) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : a + b = w1 at *
  field_simp
  subst hw1 hz1
  grind


theorem rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule012PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #16: the power order is a selection test, not a condition of the identity. -/
def rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionNondegenerate with
    id := "integration.rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.var "b"))) (.int 0)] }

theorem rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.body rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.result
      rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p * (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : a + b = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind


theorem rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule016PowerOfQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
