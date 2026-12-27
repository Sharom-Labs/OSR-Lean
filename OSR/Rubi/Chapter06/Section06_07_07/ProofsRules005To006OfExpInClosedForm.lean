module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_07Rule005ExpTimesSinhPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.int (-1)))))
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 9827
  description := "RUBI 6.7.7 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:5" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#5"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_07Rule006ExpTimesCoshPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app1 .sinh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app1 .cosh (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.int (-1)))))
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 9828
  description := "RUBI 6.7.7 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#6"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #5: closed form. -/
theorem rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.body rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sinh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n *
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n *
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_off_all_cuts : rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_off_all_cuts

/-- 6.7.7 #6: closed form. -/
theorem rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.conditions
      rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.body rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_real : rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_off_all_cuts : rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_complex : rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_07Rule005ExpTimesSinhPowerClosedForm_holds_complex : rubi06_07_07Rule005ExpTimesSinhPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm, rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_07Rule005ExpTimesSinhPowerClosedForm_holds_real : rubi06_07_07Rule005ExpTimesSinhPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm, rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule005ExpTimesSinhPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_07Rule005ExpTimesSinhPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_07Rule006ExpTimesCoshPowerClosedForm_holds_complex : rubi06_07_07Rule006ExpTimesCoshPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm, rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_07Rule006ExpTimesCoshPowerClosedForm_holds_real : rubi06_07_07Rule006ExpTimesCoshPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm, rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_07Rule006ExpTimesCoshPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_07Rule006ExpTimesCoshPowerClosedFormNondegenerate_holds_real.off_all_cuts_real
