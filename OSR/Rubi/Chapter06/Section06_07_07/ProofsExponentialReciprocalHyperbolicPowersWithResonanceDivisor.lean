module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Exponential weights: the logarithm and the actual resonant divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the logarithm and the actual divisor, not the coefficient or exponent selection tests. -/
def rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor : CalculusRule := { rubi06_07_07Rule013ExpTimesSechPowerReduction with
  id := "integration.rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor"
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.var "n") (.int 2)))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))
      (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)] }

private theorem rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.conditions rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.body rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.result rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.integrals := by
  intro env hc t hF
  simp [rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor, rubi06_07_07Rule013ExpTimesSechPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n at *
  obtain ⟨hF, hU, hn⟩ := hF
  obtain ⟨hlog, hD⟩ := hc
  have hbase := fc.sech_ne _ hU.self_of_nhds
  have h0 := K.ne_zero _ _ hn.self_of_nhds
  have hn1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sech (d + e * x)) (n + 1) :=
    hn.mono fun x h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hn2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sech (d + e * x)) (n + 2) :=
    hn.mono fun x h => K.defined_of_eq_add_int 2 h (by push_cast; ring)
  have hg := Filter.Eventually.of_forall (f := 𝓝 t) fun x => fc.sinh_def (d + e * x)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  let u := d + e * t
  let D := e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln F ^ 2)
  have darg := ((hasDerivAt_id' t).const_mul e).const_add d
  have dF := hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlog)
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  have dU := hasDerivAt_fun_comp (f := fun v => d + e * v) (hasDerivAt_fieldInterpretation_sech fc hbase) darg
  have dG := hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) darg
  have d0 := K.hasDerivAt_comp_div (f := fun v => I.fn .sech (d + e * v)) hn.self_of_nhds dU
  have d1 := K.hasDerivAt_comp_div (f := fun v => I.fn .sech (d + e * v)) hn1.self_of_nhds dU
  have dA := (((dF.const_mul (b * c * I.ln F)).fun_mul d0).mul_const D⁻¹).fun_neg
  have dB := ((((dF.const_mul (e * n)).fun_mul d1).fun_mul dG).mul_const D⁻¹).fun_neg
  refine ((dA.fun_add dB).fun_add (h1.const_mul _)).congr_deriv ?_
  have p1 := K.pow_eq_pow_mul_of_eq_add_nat h0 (n + 1) n 1 (by push_cast; ring)
  have p2 := K.pow_eq_pow_mul_of_eq_add_nat h0 (n + 2) n 2 (by push_cast; ring)
  simp only [p1, p2, pow_one]
  simp only [fc.tanh_eq, fc.sech_eq]
  have hs := fc.hsq u
  clear dF dU dG d0 d1 dA dB h1 hn hn1 hn2 p1 p2
  change I.fn .cosh u ≠ 0 at hbase
  simp only [u] at hs hbase
  generalize P.pow F (c * (a + b * t)) = W
  generalize P.pow (I.fn .cosh (d + e * t))⁻¹ n = V at *
  generalize I.fn .sinh (d + e * t) = S at *
  generalize I.fn .cosh (d + e * t) = C at *
  dsimp only [D] at *
  clear D
  generalize I.ln F = A at *
  generalize hDD : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * A ^ 2) = DD at *
  field_simp
  subst DD
  grind

def rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.heads : List HeadSemantics := []

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor_holds_real :
    rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.HoldsForAllExponentsWithHeads rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.heads], fun E _ =>
    rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor_holds_complex :
    rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.HoldsForAllExponentsWithHeads rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor.heads], fun E _ =>
    rubi06_07_07Rule013ExpTimesSechPowerReductionWithResonanceDivisor_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)⟩

/-- Keep the logarithm and the actual divisor, not the coefficient or exponent selection tests. -/
def rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor : CalculusRule := { rubi06_07_07Rule014ExpTimesCschPowerReduction with
  id := "integration.rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor"
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.var "n") (.int 2)))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))
      (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)] }

private theorem rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.conditions rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.body rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.result rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.integrals := by
  intro env hc t hF
  simp [rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor, rubi06_07_07Rule014ExpTimesCschPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n at *
  obtain ⟨hF, hU, hn⟩ := hF
  obtain ⟨hlog, hD⟩ := hc
  have hbase := fc.csch_ne _ hU.self_of_nhds
  have h0 := K.ne_zero _ _ hn.self_of_nhds
  have hn1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csch (d + e * x)) (n + 1) :=
    hn.mono fun x h => K.defined_of_eq_add_int 1 h (by push_cast; ring)
  have hn2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csch (d + e * x)) (n + 2) :=
    hn.mono fun x h => K.defined_of_eq_add_int 2 h (by push_cast; ring)
  have hg := Filter.Eventually.of_forall (f := 𝓝 t) fun x => fc.cosh_def (d + e * x)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  let u := d + e * t
  let D := e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * I.ln F ^ 2)
  have darg := ((hasDerivAt_id' t).const_mul e).const_add d
  have dF := hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlog)
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  have dU := hasDerivAt_fun_comp (f := fun v => d + e * v) (hasDerivAt_fieldInterpretation_csch fc hbase) darg
  have dG := hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) darg
  have d0 := K.hasDerivAt_comp_div (f := fun v => I.fn .csch (d + e * v)) hn.self_of_nhds dU
  have d1 := K.hasDerivAt_comp_div (f := fun v => I.fn .csch (d + e * v)) hn1.self_of_nhds dU
  have dA := (((dF.const_mul (b * c * I.ln F)).fun_mul d0).mul_const D⁻¹).fun_neg
  have dB := ((((dF.const_mul (e * n)).fun_mul d1).fun_mul dG).mul_const D⁻¹).fun_neg
  refine ((dA.fun_add dB).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have p1 := K.pow_eq_pow_mul_of_eq_add_nat h0 (n + 1) n 1 (by push_cast; ring)
  have p2 := K.pow_eq_pow_mul_of_eq_add_nat h0 (n + 2) n 2 (by push_cast; ring)
  simp only [p1, p2, pow_one]
  simp only [fc.coth_eq, fc.csch_eq]
  have hs := fc.hsq u
  clear dF dU dG d0 d1 dA dB h1 hn hn1 hn2 p1 p2
  change I.fn .sinh u ≠ 0 at hbase
  simp only [u] at hs hbase
  generalize P.pow F (c * (a + b * t)) = W
  generalize P.pow (I.fn .sinh (d + e * t))⁻¹ n = V at *
  generalize I.fn .sinh (d + e * t) = S at *
  generalize I.fn .cosh (d + e * t) = C at *
  dsimp only [D] at *
  clear D
  generalize I.ln F = A at *
  generalize hDD : e ^ 2 * n ^ 2 + -(b ^ 2 * c ^ 2 * A ^ 2) = DD at *
  field_simp
  subst DD
  grind

def rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.heads : List HeadSemantics := []

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor_holds_real :
    rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.HoldsForAllExponentsWithHeads rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.heads], fun E _ =>
    rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor_holds_complex :
    rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.HoldsForAllExponentsWithHeads rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor.heads], fun E _ =>
    rubi06_07_07Rule014ExpTimesCschPowerReductionWithResonanceDivisor_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)⟩

end OSR.Rubi
