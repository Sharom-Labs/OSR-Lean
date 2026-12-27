module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
public import OSR.Rubi.Chapter02.Section02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.ReductionExponent

@[expose] public section

/-!
# Rubi section 2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (B : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting.conditions rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting.body rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting.result rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting] at hc hF ⊢
  have hG : I.lnDefined (env "G") ∧ ∀ p, P.powDefined (env "G") p :=
    B.defined (env "G") (env "h" * env "f") (env "h" * env "g") 0 x (hN.mono fun v hv => by
      slope_values [rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting] at hv
      convert hv.1.1 using 1; ring) (.inl (by grind))
  have hB : I.lnDefined (env "F") ∧ ∀ p, P.powDefined (env "F") p :=
    B.defined (env "F") (env "e" * env "c") (env "e" * env "d") 0 x (hN.mono fun v hv => by
      slope_values [rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting] at hv
      convert hv.2.1.1 using 1; ring) (.inl (by grind))
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hF
  have e1 := L.alg.ne_zero _ _ h2
  have e2 := L.alg.ne_zero _ _ h4
  have e3 := L.alg.ne_zero _ _ h5
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting_holds_real : rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting.HoldsForAllExponents .real :=
  rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (InterpretationLaws.real) (ExponentialBaseLaws.real .none)

theorem rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting_holds_complex : rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G"] ["e", "h"] (by decide) <|
  rubi02_03Rule054ExpPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (InterpretationLaws.complex) (ExponentialBaseLaws.complex .none)

theorem rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (B : ExponentialBaseLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi02_03Rule103FunctionTimesExpPowerRewriting.conditions rubi02_03Rule103FunctionTimesExpPowerRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))
        (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))),
        (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule103FunctionTimesExpPowerRewriting.conditions F' rubi02_03Rule103FunctionTimesExpPowerRewriting.result rubi02_03Rule103FunctionTimesExpPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hc hF hz ⊢
  have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hN.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
  have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hN.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
  generalize env "F" = F, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0" = v0, env
      "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  obtain ⟨⟨hF1, hF2⟩, hF3⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF3
  have w0' := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF3
  have h6 := L.alg.ne_zero _ _ (B1.2 (n * (v0 + v1 * x))).1
  have V0 := L.fn.exp_ne (I.ln F * (v0 + v1 * x))
  have W0 := L.fn.exp_ne (I.ln F * (w0 + w1 * x))
  have eZ : I.exp (I.ln F * (w0 + w1 * x + -1 * (v0 + v1 * x))) =
      I.exp (I.ln F * (w0 + w1 * x)) * (I.exp (I.ln F * (v0 + v1 * x)))⁻¹ := by
    rw [← L.fn.exp_neg, ← L.fn.exp_add]
    congr 1
    ring
  refine ⟨⟨(B1.2 _).1, (B1.2 _).1, hz⟩, ⟨⟨⟨⟨hF1, hF2⟩, u0, ⟨B1.1, fun p => (B1.2 p).1⟩,
    B2.1, fun p => (B2.2 p).1⟩, hF3⟩, ⟨(B1.2 _).1, h6, B1.1, fun p => (B1.2 p).1⟩,
    ⟨(B1.2 _).1, w0', B1.1, fun p => (B1.2 p).1⟩, hz⟩, ?_, ?_⟩
  · rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2] at u0 ⊢
    rw [(B1.2 (w0 + w1 * x + -1 * (v0 + v1 * x))).2, eZ] at w0' ⊢
    generalize P.pow F (n * (v0 + v1 * x)) = Y at *
    generalize I.exp (I.ln F * (v0 + v1 * x)) = V at *
    generalize I.exp (I.ln F * (w0 + w1 * x)) = W at *
    have e : a + b * (W * V⁻¹) = (a * V + b * W) * V⁻¹ := by field_simp
    rw [e]
    generalize hU : a * V + b * W = U at *
    obtain rfl | a0 := eq_or_ne U 0
    · exact absurd rfl u0
    field_simp
    rw [← hU]
    ring
  · generalize P.pow F (n * (v0 + v1 * x)) = X1 at *
    generalize P.pow (a + b * P.pow F (w0 + w1 * x + -1 * (v0 + v1 * x))) n = X2 at *
    field_simp

theorem rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule103FunctionTimesExpPowerRewriting.heads rubi02_03Rule103FunctionTimesExpPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule103FunctionTimesExpPowerRewriting.heads], fun E _ => rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.real E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hc hx ⊢
  have B := ExponentialBaseLaws.real E
  have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
  have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
  generalize env "F" = F, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0" = v0, env
      "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  refine powDefined_of_eq_pos_mul_real hx.2 (Real.exp_pos (Real.log F * (v0 + v1 * x))) ?_
  rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2, (B1.2 _).2]
  have e1 : (FieldInterpretation.real.withHeadInterpretation E).exp ((FieldInterpretation.real.withHeadInterpretation E).ln F * (w0 + w1 * x)) = Real.exp
      (Real.log F * (v0 + v1 * x)) *
      (FieldInterpretation.real.withHeadInterpretation E).exp ((FieldInterpretation.real.withHeadInterpretation E).ln F *
        (w0 + w1 * x + -1 * (v0 + v1 * x))) := by
    refine .trans ?_ (Real.exp_add _ _)
    refine congrArg Real.exp ?_
    change Real.log F * _ = _ + Real.log F * _
    ring
  rw [e1]
  change _ * Real.exp (Real.log F * _) + _ = _
  ring

theorem rubi02_03Rule103FunctionTimesExpPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi02_03Rule103FunctionTimesExpPowerRewriting.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi02_03Rule103FunctionTimesExpPowerRewriting.conditions rubi02_03Rule103FunctionTimesExpPowerRewriting.body rubi02_03Rule103FunctionTimesExpPowerRewriting.offCutComplex := by
  have B := ExponentialBaseLaws.complex E
  refine branchCutsAreThin_of_condition (.ne (.app2 .add (.var "w1") (.app2 .mul (.int (-1)) (.var "v1")))
      (.int 0))
    (branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_) fun env hc hn t hF v e he => ?_
  · obtain ⟨h1, hc⟩ := hc
    slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hc h1
    simp only [rubi02_03Rule103FunctionTimesExpPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
    have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
    refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_exp t (env "a")
      (Complex.log (env "F") * (env "w0" + -1 * env "v0"))
      hc.2.2.2.2.1 (b := Complex.log (env "F") * (env "w1" + -1 * env "v1")) (mul_ne_zero
        (B.ln_ne _ B1.1 hc.2.2.2.2.2.1) h1)).congr fun v => ?_⟩
    · slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting]
      exact (B1.2 _).1
    · slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting]
      rw [(B1.2 _).2]
      refine congrArg (fun y => env "a" + env "b" * Complex.exp y) ?_
      change Complex.log (env "F") * _ = _
      ring
  · slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hc hn
    simp only [rubi02_03Rule103FunctionTimesExpPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
    have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
    have L := InterpretationLaws.complexWithHeads E
    have ic := hc.2.2.2.2.2.2
    have h := off_cut_of_offCutComplex (hE OSR.Heads.offCutComplex (by simp [rubi02_03Rule103FunctionTimesExpPowerRewriting.heads]) _ rfl) (ic.resolve_left hn)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting] at h
    have hn' := not_not.1 hn
    have hs := h.2
    refine ⟨by slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting]; exact (B1.2 _).1, ?_⟩
    slope_values [rubi02_03Rule103FunctionTimesExpPowerRewriting]
    convert hs using 4
    linear_combination v * hn'

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule103FunctionTimesExpPowerRewriting.heads rubi02_03Rule103FunctionTimesExpPowerRewriting .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule103FunctionTimesExpPowerRewriting.heads], fun E hE => ⟨rubi02_03Rule103FunctionTimesExpPowerRewriting_branch_cuts_thin_complex E hE, ?_⟩⟩
  refine rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_of_laws (F' := undefinedOnBranchCutsOf rubi02_03Rule103FunctionTimesExpPowerRewriting.body
    rubi02_03Rule103FunctionTimesExpPowerRewriting.offCutComplex) (InterpretationLaws.complexWithHeads E) (.complex E) ?_
  refine restrictedIntegrandHasValueAndPowers_complex E _ _ rubi02_03Rule103FunctionTimesExpPowerRewriting.offCutComplex [] _ ?_
  simp [rubi02_03Rule103FunctionTimesExpPowerRewriting]

theorem rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule103FunctionTimesExpPowerRewriting.heads rubi02_03Rule103FunctionTimesExpPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1", "w0", "w1"] (by decide) rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_off_all_cuts

theorem rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (B : ExponentialBaseLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi02_03Rule104FunctionTimesExpPowerRewriting.conditions rubi02_03Rule104FunctionTimesExpPowerRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp
        (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0")
        (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul
        (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0")
        (.app2 .mul (.var "v1") (.var "x")))))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule104FunctionTimesExpPowerRewriting.conditions F' rubi02_03Rule104FunctionTimesExpPowerRewriting.result rubi02_03Rule104FunctionTimesExpPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hc hF hz ⊢
  have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hN.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
  have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hN.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0"
      = v0, env "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  obtain ⟨⟨hF1, hF2⟩, hF3⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF3
  have w0' := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF3
  have h6 := L.alg.ne_zero _ _ (B1.2 (n * (v0 + v1 * x))).1
  have V0 := L.fn.exp_ne (I.ln F * (v0 + v1 * x))
  have W0 := L.fn.exp_ne (I.ln G * (w0 + w1 * x))
  have eZ : I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x)) =
      I.exp (I.ln G * (w0 + w1 * x)) * (I.exp (I.ln F * (v0 + v1 * x)))⁻¹ := by
    rw [L.fn.exp_add, ← L.fn.exp_neg]
    congr 2
    ring
  refine ⟨⟨(B1.2 _).1, ⟨B2.1, B1.1⟩, hz⟩, ⟨⟨⟨⟨hF1, hF2⟩, u0, ⟨B1.1, fun p => (B1.2 p).1⟩,
    B2.1, fun p => (B2.2 p).1⟩, hF3⟩, ⟨(B1.2 _).1, h6, B1.1, fun p => (B1.2 p).1⟩,
    ⟨⟨B2.1, B1.1⟩, w0'⟩, hz⟩, ?_, ?_⟩
  · rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2] at u0 ⊢
    rw [eZ] at w0' ⊢
    generalize P.pow F (n * (v0 + v1 * x)) = Y at *
    generalize I.exp (I.ln F * (v0 + v1 * x)) = V at *
    generalize I.exp (I.ln G * (w0 + w1 * x)) = W at *
    have e : a + b * (W * V⁻¹) = (a * V + b * W) * V⁻¹ := by field_simp
    rw [e]
    generalize hU : a * V + b * W = U at *
    obtain rfl | a0 := eq_or_ne U 0
    · exact absurd rfl u0
    field_simp
    rw [← hU]
    ring
  · generalize P.pow F (n * (v0 + v1 * x)) = X1 at *
    generalize P.pow (a + b * I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x))) n =
      X2 at *
    field_simp

theorem rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule104FunctionTimesExpPowerRewriting.heads rubi02_03Rule104FunctionTimesExpPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule104FunctionTimesExpPowerRewriting.heads], fun E _ => rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.real E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hc hx ⊢
  have B := ExponentialBaseLaws.real E
  have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
  have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0"
      = v0, env "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  refine powDefined_of_eq_pos_mul_real hx.2 (Real.exp_pos (Real.log F * (v0 + v1 * x))) ?_
  rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2]
  have e1 : (FieldInterpretation.real.withHeadInterpretation E).exp ((FieldInterpretation.real.withHeadInterpretation E).ln G * (w0 + w1 * x)) = Real.exp
      (Real.log F * (v0 + v1 * x)) *
      (FieldInterpretation.real.withHeadInterpretation E).exp ((FieldInterpretation.real.withHeadInterpretation E).ln G * (w0 + w1 * x) + -1 *
        (FieldInterpretation.real.withHeadInterpretation E).ln F * (v0 + v1 * x)) := by
    refine .trans ?_ (Real.exp_add _ _)
    refine congrArg Real.exp ?_
    change Real.log G * _ = _ + (Real.log G * _ + -1 * Real.log F * _)
    ring
  rw [e1]
  change _ * Real.exp (Real.log F * _) + _ = _
  ring

theorem rubi02_03Rule104FunctionTimesExpPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi02_03Rule104FunctionTimesExpPowerRewriting.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi02_03Rule104FunctionTimesExpPowerRewriting.conditions rubi02_03Rule104FunctionTimesExpPowerRewriting.body rubi02_03Rule104FunctionTimesExpPowerRewriting.offCutComplex := by
  have B := ExponentialBaseLaws.complex E
  refine branchCutsAreThin_of_condition (.ne (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.var "w1"))
      (.app2 .mul
    (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.var "v1"))) (.int 0))
    (branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_) fun env hc hn t hF v e he => ?_
  · obtain ⟨h1, hc⟩ := hc
    slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hc h1
    simp only [rubi02_03Rule104FunctionTimesExpPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
    have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
    refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_exp t (env "a")
      (Complex.log (env "G") * env "w0" + -1 * Complex.log (env "F") * env "v0")
      hc.2.2.2.2.1 (b := Complex.log (env "G") * env "w1" + -1 * Complex.log (env "F") * env "v1")
        h1.2).congr fun v => ?_⟩
    · slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting]
      exact ⟨B2.1, B1.1⟩
    · slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting]
      refine congrArg (fun y => env "a" + env "b" * Complex.exp y) ?_
      change Complex.log (env "G") * _ + -1 * Complex.log (env "F") * _ = _
      ring
  · slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hc hn
    simp only [rubi02_03Rule104FunctionTimesExpPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.1)
    have B2 := B.lnDefined_of_exponent_deriv_ne_zero (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at hv; exact hv.1.2)
    have L := InterpretationLaws.complexWithHeads E
    have ic := hc.2.2.2.2.2.2.2
    have h := off_cut_of_offCutComplex (hE OSR.Heads.offCutComplex (by simp [rubi02_03Rule104FunctionTimesExpPowerRewriting.heads]) _ rfl) (ic.resolve_left hn)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting] at h
    have hn' := not_and_not_right.1 hn ⟨B2.1, B1.1⟩
    have hs := h.2
    refine ⟨by slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting]; exact ⟨B2.1, B1.1⟩, ?_⟩
    slope_values [rubi02_03Rule104FunctionTimesExpPowerRewriting]
    rw [(B1.2 _).2, (B2.2 _).2, ← L.fn.exp_neg, ← L.fn.exp_add] at hs
    convert hs using 4
    linear_combination v * hn'

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule104FunctionTimesExpPowerRewriting.heads rubi02_03Rule104FunctionTimesExpPowerRewriting .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule104FunctionTimesExpPowerRewriting.heads], fun E hE => ⟨rubi02_03Rule104FunctionTimesExpPowerRewriting_branch_cuts_thin_complex E hE, ?_⟩⟩
  refine rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_of_laws (F' := undefinedOnBranchCutsOf rubi02_03Rule104FunctionTimesExpPowerRewriting.body
    rubi02_03Rule104FunctionTimesExpPowerRewriting.offCutComplex) (InterpretationLaws.complexWithHeads E) (.complex E) ?_
  refine restrictedIntegrandHasValueAndPowers_complex E _ _ rubi02_03Rule104FunctionTimesExpPowerRewriting.offCutComplex [] _ ?_
  simp [rubi02_03Rule104FunctionTimesExpPowerRewriting]

theorem rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule104FunctionTimesExpPowerRewriting.heads rubi02_03Rule104FunctionTimesExpPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F", "G"] ["v0", "v1", "w0", "w1"] (by decide) rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_off_all_cuts

end OSR.Rubi
