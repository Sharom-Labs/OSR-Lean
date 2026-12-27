module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule011LinearPowerTimesSinhOfQuadraticReduction
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule012LinearPowerTimesCoshOfQuadraticReduction
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule013LinearPowerTimesSinhOfQuadraticReduction
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule014LinearPowerTimesCoshOfQuadraticReduction
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule015LinearPowerTimesSinhOfQuadraticReduction
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule016LinearPowerTimesCoshOfQuadraticReduction
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule017LinearPowerTimesSinhOfQuadraticReduction
public import OSR.Rubi.Chapter06.Section06_01_13.ProofsRule018LinearPowerTimesCoshOfQuadraticReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Affine powers times a quadratic hyperbolic function

Both recurrences use the product rule on an integer shift of the affine power.
The one-integral cases use `e * (b + 2*c*x) = 2*c*(d + e*x)`; the
other cases retain the extra integral from the difference `b*e - 2*c*d`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem hasDerivAt_comp_quadratic {f : 𝕜 → 𝕜} {a b c t y : 𝕜}
    (hf : HasDerivAt f y (a + b * t + c * t ^ 2)) :
    HasDerivAt (fun v => f (a + b * v + c * v ^ 2))
      (y * (b * 1 + c * (2 * t ^ (2 - 1) * 1))) t :=
  hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) hf
    ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add
      (((hasDerivAt_id' t).fun_pow 2).const_mul c))

private theorem pow_add_neg_natCast {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) {z m : 𝕜} (hz : z ≠ 0) (j : ℕ) :
    P.pow z (m + -(j : 𝕜)) = P.pow z m / z ^ j := by
  rw [K.pow_eq_pow_mul_of_eq_add_nat hz m (m + -(j : 𝕜)) j (by ring)]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hz)).symm

variable [CharZero 𝕜]


def rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:11"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions, rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.cosh _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 1
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 2
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule011LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:12"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions, rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.sinh _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 1
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 2
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule012LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate with
  id := "integration.rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:13"
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions, rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn2 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.cosh _))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 1
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 2
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule013LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:14"
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn2 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.sinh _))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 1
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    simpa using pow_add_neg_natCast K (m := m) hb10 2
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:15"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions, rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hden⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  obtain ⟨hn2, hn3⟩ := hden
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.sinh _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule015LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:16"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions, rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hden⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  obtain ⟨hn2, hn3⟩ := hden
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.cosh _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule016LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:17"
  conditions := [.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions, rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hden := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  obtain ⟨hn2, hn3⟩ := hden
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.sinh _))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule017LinearPowerTimesSinhOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

def rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions : CalculusRule := { rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate with
  id := "integration.rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:18"
  conditions := [.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.conditions
      rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.body rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.result
      rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions, rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hden := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  obtain ⟨hn2, hn3⟩ := hden
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_comp_quadratic (a := a) (b := b) (c := c) (fc.cosh _))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_real : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .real :=
  rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_complex : rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule018LinearPowerTimesCoshOfQuadraticReductionWithExactConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
