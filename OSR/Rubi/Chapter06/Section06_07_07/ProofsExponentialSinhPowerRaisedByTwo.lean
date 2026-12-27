module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule007ExpTimesSinhPowerReduction
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Raising the sinh power by two requires the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions : CalculusRule := { rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate with
  id := "integration.rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:7"
  conditions := [.defined (.app1 .ln (.var "F")),
    .ne (.var "n") (.int (-2)),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int (-1))] }

theorem rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.conditions
      rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.body
        rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.result
      rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions, rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate, rubi06_07_07Rule007ExpTimesSinhPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hlf1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sinh (d + e * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have darg := ((hasDerivAt_id' t).const_mul e).const_add d
  have dF := hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  have dS := hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) darg
  have dC := hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) darg
  have dS2 := K.hasDerivAt_comp_div (f := fun v => I.fn .sinh (d + e * v)) hd1.self_of_nhds dS
  have dS1 := K.hasDerivAt_comp_div (f := fun v => I.fn .sinh (d + e * v)) hd2.self_of_nhds dS
  have d1 := ((((dF.const_mul (b * c * I.ln F)).fun_mul dS2).mul_const
    (e ^ 2 * (n + 1) * (n + 2))⁻¹)).fun_neg
  have d2 := ((dF.fun_mul dC).fun_mul dS1).mul_const (e * (n + 1))⁻¹
  refine (((d1.fun_add d2).fun_add (h1.const_mul _))).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n *
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.sinh (d + e * t)) n *
    (I.fn UnaryOperation.sinh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.sinh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.cosh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.sinh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

def rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions_holds_real :
    rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions_holds_complex :
    rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.HoldsForAllExponentsWithHeads rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi06_07_07Rule007ExpTimesSinhPowerReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)⟩

end OSR.Rubi
