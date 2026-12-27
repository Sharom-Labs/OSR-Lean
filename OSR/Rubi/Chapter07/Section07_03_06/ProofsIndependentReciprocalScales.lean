module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ReciprocalLocalFactor
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ScaledPolynomialCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Reciprocal substitution without a coefficient equation -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def reciprocalBinomialBase : Expr :=
  (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))

private theorem independent_reciprocal_cuts (E : HeadInterpretation ℂ) (F : Expr)
    (h : ∀ (env : String → ℂ) (x : ℂ), TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) F → x ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" [.ne (.var "d") (.int 0)] F [(.var "x"), reciprocalBinomialBase] := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  read_rule at hc
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun _ => trivial, .inl (HasNonzeroDerivativeNear.var t)⟩
  · have hn := hF.mono fun w hw => mul_ne_zero hc (h env w hw)
    refine ⟨hn.mono fun w hw => by simpa [reciprocalBinomialBase, TermIsDefined, exprValue] using hw, ?_⟩
    have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" w) reciprocalBinomialBase =
        1 + env "c" * (env "d" * w)⁻¹ := by
      simp only [reciprocalBinomialBase]
      read_rule
    simpa only [heq] using normalized_monomial_varies_or_off_cut (b := env "c")
      (((HasNonzeroDerivativeNear.var t).const_mul (c := env "d") hc).inv hn)

private theorem reciprocal_binomial_log_derivatives {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {c d t : 𝕜} (d0 : d ≠ 0) (t0 : t ≠ 0) (hu : c + d * t ≠ 0) :
    ∃ r, HasLogarithmicDerivativeAt (fun v => 1 + c * (d * v)⁻¹) r t ∧
      HasLogarithmicDerivativeAt (fun v => c + d * v) (0 + (t⁻¹ + r)) t := by
  have eqv (v : 𝕜) (v0 : v ≠ 0) : c + d * v = d * (v * (1 + c * (d * v)⁻¹)) := by
    field_simp
    ring
  have v0 : 1 + c * (d * t)⁻¹ ≠ 0 := fun h => hu (by rw [eqv t t0, h]; simp)
  have sV := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + c * (d * v)⁻¹)
    (hasDerivAt_one_add_div_mul _ _ t0) v0
  exact ⟨_, sV, ((HasLogarithmicDerivativeAt.const d0 t).mul ((hasLogarithmicDerivativeAt_id t0).mul sV)).congr
    ((eventually_ne_nhds t0).mono eqv)⟩

/-- The exponential and binomial scales are independent in the reciprocal substitution. -/
def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale : CalculusRule :=
  { rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution with
    id := "integration.rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale"
    offCutComplex := [(.var "x"), reciprocalBinomialBase]
    description := "Reciprocal substitution with independent inverse-hyperbolic scale"
    conditions := [.ne (.var "d") (.int 0)] }

def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale.heads : List HeadSemantics := []

theorem rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale.heads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale.heads], fun E _ => ⟨independent_reciprocal_cuts E _ (fun env x hx => by
    simp only [rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution] at hx
    read_rule at hx
    exact right_ne_zero_of_mul hx.2.1), ?_⟩⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, reciprocalBinomialBase] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hU, w0, hs⟩, hD, hV⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((complex_power_half_defined_iff_mem_slitPlane t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExtension.complexWithHeads E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExtension.complexWithHeads E).pow t⁻¹ (q + 2) = (PowerExtension.complexWithHeads E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have d0 : env "d" ≠ 0 := hc
  have dV : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    exact .inl ((complex_power_half_defined_iff_mem_slitPlane _).1 (hV.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h))
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  obtain ⟨_, sV, sU⟩ := reciprocal_binomial_log_derivatives d0 t0 (L.pow.ne_zero _ _ hU)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sY.pow L (dY (env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA, eN]
    have y1 := y0 (env "p")
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "p") = W at y1 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
    simp

  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

/-- The exponential and binomial scales are independent in the reciprocal substitution. -/
def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale : CalculusRule :=
  { rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution with
    id := "integration.rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale"
    offCutComplex := [(.var "x"), reciprocalBinomialBase]
    description := "Reciprocal substitution with independent inverse-hyperbolic scale"
    conditions := [.ne (.var "d") (.int 0)] }

def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale.heads : List HeadSemantics := []

theorem rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale.heads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale.heads], fun E _ => ⟨independent_reciprocal_cuts E _ (fun env x hx => by
    simp only [rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution] at hx
    read_rule at hx
    exact right_ne_zero_of_mul hx.2.1), ?_⟩⟩
  have F := InverseFunctionLawsNearPoint.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.complexWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.complexWithHeads E).pow v⁻¹ (env "m" + env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, reciprocalBinomialBase] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨⟨hm, hU⟩, w0, hs⟩, hD, hV⟩, hx⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.complexWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.complexWithHeads E).powDefined t⁻¹ q := fun q => .inl (inv_mem_slitPlane ((complex_power_half_defined_iff_mem_slitPlane t).1 (hx.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h)))
  have sY := sX.inv
  have q2 : (PowerExtension.complexWithHeads E).powDefined t⁻¹ 2 := dY 2
  have p2 : (PowerExtension.complexWithHeads E).pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  have dA : ∀ q, (PowerExtension.complexWithHeads E).pow t⁻¹ (q + 2) = (PowerExtension.complexWithHeads E).pow t⁻¹ q * (t ^ 2)⁻¹ := fun q => by rw [(L.alg.add _ _ _ (dY q) q2).2, p2]
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  have d0 : env "d" ≠ 0 := hc
  have dV : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => by
    exact .inl ((complex_power_half_defined_iff_mem_slitPlane _).1 (hV.resolve_left fun ⟨k, h, _⟩ => one_half_ne_int k h))
  have v0 := L.pow.ne_zero _ _ (dV 1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  obtain ⟨_, sV, sU⟩ := reciprocal_binomial_log_derivatives d0 t0 (L.pow.ne_zero _ _ hU)
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℂ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m" + env "p")))).mul (sU.pow L hU)).mul (sV.pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [zero_mul, add_zero, dA, eN]
    have y1 := y0 (env "m" + env "p")
    generalize (PowerExtension.complexWithHeads E).pow t⁻¹ (env "m" + env "p") = W at y1 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = V at V0 ⊢
    field_simp
    simp

  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm : CalculusRule := {rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution with
  id := "integration.rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.int (-1)))))]
  offCutComplex := []
  conditions := [.ne (.var "d") (.int 0)]}

def rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm.heads : List HeadSemantics := []

theorem rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm.heads rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * v)⁻¹)) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have d0 : env "d" ≠ 0 := hc
  obtain ⟨_, sV, sU⟩ := reciprocal_binomial_log_derivatives d0 t0 (L.pow.ne_zero _ _ hU)
  have dV : ∀ q, (PowerExtension.realWithHeads E).powDefined
      ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * t)⁻¹)) q :=
    fun q => .inl (abs_pos.2 sV.1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, ((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sY.pow L (dY (env "p")))).mul (sU.pow L hU)).mul ((sV.abs E).pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [eN]
    simp only [inv_pow]
    have y1 := y0 (env "p")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "p") = W at y1 ⊢
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * t)⁻¹)) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm : CalculusRule := {rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution with
  id := "integration.rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))) (.app2 .add (.var "m") (.var "p")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app1 .abs (.var "x")) (.app2 .add (.var "m") (.var "p")))) (.int (-1)))))]
  offCutComplex := []
  conditions := [.ne (.var "d") (.int 0)]}

def rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm.heads : List HeadSemantics := []

theorem rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm.heads rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal_near (n := "I1") (by decide) fun env hc => ⟨fun v => -1 * (PowerExtension.realWithHeads E).pow (env "e" * v) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v⁻¹) (env "m" + env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * v)⁻¹)) (env "p"))⁻¹, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  have eN : (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  simp only [eA, eB, eZ, X, one_mul]
  have sX := hasLogarithmicDerivativeAt_id t0
  have dY : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) q := fun q => .inl (abs_pos.2 (inv_ne_zero t0))
  have sY := sX.inv.abs E
  have sC : HasLogarithmicDerivativeAt (fun v => env "e" * v) _ t := (HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) t).mul sX
  have d0 : env "d" ≠ 0 := hc
  obtain ⟨_, sV, sU⟩ := reciprocal_binomial_log_derivatives d0 t0 (L.pow.ne_zero _ _ hU)
  have dV : ∀ q, (PowerExtension.realWithHeads E).powDefined
      ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * t)⁻¹)) q :=
    fun q => .inl (abs_pos.2 sV.1)
  have eV : 1 + env "c" * t⁻¹ * (env "d")⁻¹ = 1 + env "c" * (env "d" * t)⁻¹ := by rw [mul_inv]; ring
  simp only [eV]
  have V0 := L.pow_ne (dV (env "p"))
  have y0 := fun q => L.pow_ne (dY q)
  refine ⟨t0, ?_, (((((HasLogarithmicDerivativeAt.const (by norm_num : (-1 : ℝ) ≠ 0) t).mul (sC.pow L hm)).mul (sY.pow L (dY (env "m" + env "p")))).mul (sU.pow L hU)).mul ((sV.abs E).pow L (dV (env "p"))).inv).hasDerivAt_zero (by ring), ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [eN]
    simp only [inv_pow]
    have y1 := y0 (env "m" + env "p")
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t⁻¹) (env "m" + env "p") = W at y1 ⊢
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * t)⁻¹)) (env "p") = V at V0 ⊢
    field_simp
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, t0, *]

private def reciprocalScaleSampleReal : String → ℝ
  | "c" => 0
  | "x" => -2
  | "e" => -1
  | _ => 1

private theorem reciprocal_scale_057_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := reciprocalScaleSampleReal
    let r := rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution, reciprocalBinomialBase, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [reciprocalScaleSampleReal, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]
  exact ⟨1, by norm_num⟩


private theorem reciprocal_scale_060_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := reciprocalScaleSampleReal
    let r := rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScaleRealForm, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution, reciprocalBinomialBase, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [reciprocalScaleSampleReal, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]
  exact ⟨1, by norm_num⟩


private def reciprocalScaleSampleComplex : String → ℂ
  | "c" => 0
  | "x" => 2
  | "e" => 1
  | _ => 1

private theorem reciprocal_scale_057_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := reciprocalScaleSampleComplex
    let r := rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitutionIndependentScale, rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution, reciprocalBinomialBase, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [reciprocalScaleSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem reciprocal_scale_060_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := reciprocalScaleSampleComplex
    let r := rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitutionIndependentScale, rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution, reciprocalBinomialBase, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [reciprocalScaleSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

end OSR.Rubi
