module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Exponentially weighted hyperbolic integration by parts with the true divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

omit [CharZero 𝕜] in
private theorem primitive_power (L : InterpretationLaws I P) {f x m : 𝕜}
    (h : P.powDefined (f*x) m) (hm : m+1 ≠ 0) :
    P.powDefined (f*x) (m+1) ∧ f ≠ 0 ∧
    HasDerivAt (fun v => P.pow (f*v) (m+1) * (f*(m+1))⁻¹) (P.pow (f*x) m) x := by
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ h)
  have hs := L.shift (e := m+1) (r := P.pow (f*x) m * (f*x)) 1 1 h rfl
    (by push_cast; ring) (by simp)
  refine ⟨hs.1, hf, ((L.pow.hasDerivAt_comp_div hs.1 ((hasDerivAt_id' x).const_mul f)).mul_const _).congr_deriv ?_⟩
  rw [hs.2]
  field_simp [right_ne_zero_of_mul (L.pow.ne_zero _ _ h)]

/-- The result needs a logarithm of the exponential base and the parts divisor. -/
def rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor : CalculusRule := { rubi06_07_07Rule039XPowerTimesExpTimesSinhReduction with
  id := "integration.rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor"
  conditions := [.defined (.app1 .ln (.var "F")), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

def rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.conditions rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.body
      rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.result rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.integrals := by
  intro env hc x hF
  simp [rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor, rubi06_07_07Rule039XPowerTimesExpTimesSinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
    env "d" = d, env "e" = e at *
  obtain ⟨hln, hm⟩ := hc
  have hShift : ∀ᶠ t in 𝓝 x, P.powDefined (f*t) (m+1) := hF.1.mono fun t ht => (primitive_power L ht hm).1
  obtain ⟨_, hf, hP⟩ := primitive_power L hF.1.self_of_nhds hm
  have hExp := (L.alg.const_base F (c*(a+b*x)) hln).comp x
    ((((hasDerivAt_id' x).const_mul b).const_add a).const_mul c)
  have hHyp := (L.fn.sinh (d+e*x)).comp x (((hasDerivAt_id' x).const_mul e).const_add d)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hV := ((hP.fun_mul hExp).fun_mul hHyp).fun_add (h1.const_mul (-e * (f*(m+1))⁻¹))
  convert hV.fun_add (h2.const_mul (-b*c*I.ln F*(f*(m+1))⁻¹)) using 1
  · funext v
    simp only [Function.comp_apply, mul_inv_rev]
    ring
  simp only [Function.comp_apply]
  generalize P.pow F (c * (a + b * x)) = W at *
  generalize P.pow (f * x) (m + 1) = B at *
  generalize I.fn UnaryOperation.sinh (d + e*x) = H at *
  generalize I.fn UnaryOperation.cosh (d + e*x) = C at *
  simp only [mul_inv_rev]
  ring

theorem rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.heads rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.heads], fun E _ =>
    rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.heads rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor.heads], fun E _ =>
    rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionWithPartsDivisor_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The result needs a logarithm of the exponential base and the parts divisor. -/
def rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor : CalculusRule := { rubi06_07_07Rule040XPowerTimesExpTimesCoshReduction with
  id := "integration.rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor"
  conditions := [.defined (.app1 .ln (.var "F")), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

def rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.conditions rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.body
      rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.result rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.integrals := by
  intro env hc x hF
  simp [rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor, rubi06_07_07Rule040XPowerTimesExpTimesCoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
    env "d" = d, env "e" = e at *
  obtain ⟨hln, hm⟩ := hc
  have hShift : ∀ᶠ t in 𝓝 x, P.powDefined (f*t) (m+1) := hF.1.mono fun t ht => (primitive_power L ht hm).1
  obtain ⟨_, hf, hP⟩ := primitive_power L hF.1.self_of_nhds hm
  have hExp := (L.alg.const_base F (c*(a+b*x)) hln).comp x
    ((((hasDerivAt_id' x).const_mul b).const_add a).const_mul c)
  have hHyp := (L.fn.cosh (d+e*x)).comp x (((hasDerivAt_id' x).const_mul e).const_add d)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hV := ((hP.fun_mul hExp).fun_mul hHyp).fun_add (h1.const_mul (-e * (f*(m+1))⁻¹))
  convert hV.fun_add (h2.const_mul (-b*c*I.ln F*(f*(m+1))⁻¹)) using 1
  · funext v
    simp only [Function.comp_apply, mul_inv_rev]
    ring
  simp only [Function.comp_apply]
  generalize P.pow F (c * (a + b * x)) = W at *
  generalize P.pow (f * x) (m + 1) = B at *
  generalize I.fn UnaryOperation.cosh (d + e*x) = H at *
  generalize I.fn UnaryOperation.sinh (d + e*x) = C at *
  simp only [mul_inv_rev]
  ring

theorem rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.heads rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.heads], fun E _ =>
    rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.heads rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor.heads], fun E _ =>
    rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionWithPartsDivisor_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
