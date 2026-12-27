module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: powers of `arcsin √(1 + b x²)` and `arccos √(1 + b x²)`, by substitution

With `y = √(1 + b x²)`: `1 - y² = -b x²`, and `√(-b x²)/(b x)` is locally constant. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `√(-b x²)/(b x)` is locally constant. -/
theorem Section05_01_06.hasDerivAt_sqrt_neg_mul_sq_div_zero [CharZero 𝕜] (L : InterpretationLaws I P) {b t : 𝕜} (b0 : b ≠ 0) (t0 : t ≠ 0)
    (h : I.rootDefined (-1 * b * t ^ 2) 2) :
    HasDerivAt (fun v => I.root (-1 * b * v ^ 2) 2 * (b * v)⁻¹) 0 t := by
  have w0 : -1 * b * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) b0) (pow_ne_zero 2 t0)
  have h1 : HasDerivAt (fun v => -1 * b * v ^ 2) (-1 * b * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (-1 * b)
  have h2 := (L.hasDerivAt_root_comp h1 h w0).1
  have h0 : HasDerivAt (fun v => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  have h3 := h0.fun_inv (mul_ne_zero b0 t0)
  refine (h2.fun_mul h3).congr_deriv ?_
  generalize I.root (-1 * b * t ^ 2) 2 = r
  field_simp
  ring

theorem rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.conditions (undefinedAtZerosOf rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.body rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.excluded) rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.result rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution, undefinedAtZerosOf] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.root (1 + env "b" * v ^ 2) 2, fun v => env "b" * v * (I.root (1 + env "b" * v ^ 2) 2)⁻¹,
    fun v => I.root (-1 * env "b" * v ^ 2) 2 * (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => rfl, fun t ht _ => ?_⟩
  have t0 : t ≠ 0 := by tauto
  have hU : I.rootDefined (1 + env "b" * t ^ 2) 2 := by tauto
  have Y0 : I.root (1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have eY := L.root_sq _ hU
  have U0 : 1 + env "b" * t ^ 2 ≠ 0 := fun h => Y0 (by simpa [h] using eY)
  have hf : I.fnDefined .arcsin (I.root (1 + env "b" * t ^ 2) 2) := by tauto
  have hr := ic.arcsin_root _ hf
  have e1 : 1 - I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  have e2 : 1 + -1 * I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  rw [e1] at hr
  have w0 : -1 * env "b" * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) hc) (pow_ne_zero 2 t0)
  have r0 := L.root_ne_zero hr w0
  have hu : HasDerivAt (fun v => 1 + env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add 1
  have hd := (L.hasDerivAt_root_comp hu hU U0).1
  have k := mul_ne_zero hc t0
  simp only [e2]
  refine ⟨hd.congr_deriv ?_, mul_ne_zero k (inv_ne_zero Y0), Section05_01_06.hasDerivAt_sqrt_neg_mul_sq_div_zero L hc t0 hr, ?_⟩
  · rw [show (1 + env "b" * t ^ 2)⁻¹ = (I.root (1 + env "b" * t ^ 2) 2 ^ 2)⁻¹ by rw [eY]]
    field_simp
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu e1 e2 eY
     generalize P.pow (I.fn .arcsin (I.root (1 + env "b" * t ^ 2) 2)) (env "n") = N at *
     generalize I.root (1 + env "b" * t ^ 2) 2 = y at *
     generalize I.root (-1 * env "b" * t ^ 2) 2 = s at *
     field_simp
     ring)

theorem rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩⟩

theorem rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) nonzeroDerivativeMapsAreOpen_complex⟩⟩

theorem rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (h1 : I.fnDefined .arccos (I.root 1 2) → I.fn .arccos (I.root 1 2) = 0) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.conditions rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.body rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.result rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.root (1 + env "b" * v ^ 2) 2, fun v => env "b" * v * (I.root (1 + env "b" * v ^ 2) 2)⁻¹,
    fun v => I.root (-1 * env "b" * v ^ 2) 2 * (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => rfl, fun t ht _ => ?_⟩
  have t0 : t ≠ 0 := by
    rintro rfl
    refine L.pow.ne_zero _ _ (by tauto : P.powDefined (I.fn .arccos (I.root (1 + env "b" * 0 ^ 2) 2)) (env "n")) ?_
    simpa using h1 (by simpa using (by tauto : I.fnDefined .arccos (I.root (1 + env "b" * 0 ^ 2) 2)))
  have hU : I.rootDefined (1 + env "b" * t ^ 2) 2 := by tauto
  have Y0 : I.root (1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have eY := L.root_sq _ hU
  have U0 : 1 + env "b" * t ^ 2 ≠ 0 := fun h => Y0 (by simpa [h] using eY)
  have hf : I.fnDefined .arccos (I.root (1 + env "b" * t ^ 2) 2) := by tauto
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have e1 : 1 - I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  have e2 : 1 + -1 * I.root (1 + env "b" * t ^ 2) 2 ^ 2 = -1 * env "b" * t ^ 2 := by rw [eY]; ring
  rw [e1] at hr
  have w0 : -1 * env "b" * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) hc) (pow_ne_zero 2 t0)
  have r0 := L.root_ne_zero hr w0
  have hu : HasDerivAt (fun v => 1 + env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add 1
  have hd := (L.hasDerivAt_root_comp hu hU U0).1
  have k := mul_ne_zero hc t0
  simp only [e2]
  refine ⟨hd.congr_deriv ?_, mul_ne_zero k (inv_ne_zero Y0), Section05_01_06.hasDerivAt_sqrt_neg_mul_sq_div_zero L hc t0 hr, ?_⟩
  · rw [show (1 + env "b" * t ^ 2)⁻¹ = (I.root (1 + env "b" * t ^ 2) 2 ^ 2)⁻¹ by rw [eY]]
    field_simp
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu e1 e2 eY
     generalize P.pow (I.fn .arccos (I.root (1 + env "b" * t ^ 2) 2)) (env "n") = N at *
     generalize I.root (1 + env "b" * t ^ 2) 2 = y at *
     generalize I.root (-1 * env "b" * t ^ 2) 2 = s at *
     field_simp)

noncomputable def rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real
    (fun _ => by change Real.arccos √1 = 0; simp)⟩

theorem rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) nonzeroDerivativeMapsAreOpen_complex
    (fun h => by
      replace h : 1 - ((1 : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 ∈ Complex.slitPlane := h
      simp at h)⟩

end

end OSR.Rubi
