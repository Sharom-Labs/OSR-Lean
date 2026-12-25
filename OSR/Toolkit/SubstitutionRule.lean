module

public import OSR.FractionalPower.Functions
public import OSR.HeadSemantics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Substitution rules, proved pointwise

`substitutionHoldsForAllExponents_of_local` proves a rule `∫ F dx = c · (∫ H dy)[y = g(x)]` from facts at one
point: the substitution `g` has a strict derivative `g' ≠ 0`, `H(g(v))` is defined wherever `F(v)`
is, and `F = c · H(g) · g'`.  That `H` is defined around `g(t)`, as the statement asks, follows
because `g` is an open map there.  The rest of the file has the interpretations with heads of the
function laws in `TrigAndExpLaws`, strict derivatives of the substitutions that rules use, and the rules
that leave the integral as it is.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x n : String}
  {cs : List Condition} {F G H g : Expr}

/-! ### The rule -/

/-- A rule with one substitution `y = g(x)`, whose result is `c · (∫ H dy)[y = g(x)]` for a constant
`c`, holds if at every point `F = c · H(g) · g'`. -/
theorem substitutionHoldsForAllExponents_of_local [CompleteSpace 𝕜]
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) → ∃ c g' : 𝕜,
        (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) g) ∧
        HasStrictDerivAt (fun v => evalWithPowers I P (Function.update env x v) g) g' t ∧ g' ≠ 0 ∧
        (∀ᶠ v in 𝓝 t, DefinedWithPowers I P
          (Function.update env x (evalWithPowers I P (Function.update env x v) g)) H) ∧
        evalWithPowers I P (Function.update env x t) F = c * (evalWithPowers I P
          (Function.update env x (evalWithPowers I P (Function.update env x t) g)) H * g') ∧
        ∀ (Φ : String → 𝕜 → 𝕜) (v : 𝕜),
          DefinedWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x v) G ∧
          evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x v) G =
            c * Φ n (evalWithPowers I P (Function.update env x v) g)) :
    SubstitutionHoldsForAllExponents I P x cs F G [(n, H)] [(n, g)] := by
  intro env hcs t hF
  obtain ⟨c, g', hg, hd, hg', hH, hFt, hG⟩ := h env hcs t hF
  have hat : ∀ v, substitutedValueAtWithPowers I P env [(n, g)] x n v = evalWithPowers I P (Function.update env x v) g :=
    fun v => by simp [substitutedValueAtWithPowers]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun v => (hG Φ v).1, ?_⟩⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    refine ⟨hg.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact hv
    · simp only [hat]
      rw [← hd.map_nhds_eq hg']
      exact hH
  · have hΦ := hΦ (n, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t hd.hasDerivAt).const_mul c
    rw [← hFt] at this
    exact this.congr_of_eventuallyEq (.of_forall fun v => (hG Φ v).2)

/-- A rule whose result is the integral it starts from. -/
theorem reductionHoldsForAllExponents_self (hn : n ≠ x) :
    ReductionHoldsForAllExponents I P x cs F (.var n) [(n, F)] := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun v => trivial, ?_⟩⟩
  · obtain rfl : i = (n, F) := by simpa using hi
    exact hF
  · exact (hΦ (n, F) (by simp)).congr_of_eventuallyEq
      (.of_forall fun v => by simp [evalWithPowers, assignmentWithIntegralValues, Function.update_of_ne hn])

/-- A power with a numeral exponent is the integer power. -/
theorem PowerDerivativeLaws.pow_ofNat (K : PowerDerivativeLaws I P) (u : 𝕜) (k : ℕ) [k.AtLeastTwo] :
    P.pow u (OfNat.ofNat k : 𝕜) = u ^ (OfNat.ofNat k : ℕ) := by
  have := K.pow_int u (OfNat.ofNat k)
  simpa using this

/-! ### Function laws with heads -/

theorem TrigAndExpLaws.realWithHeads (E : HeadInterpretation ℝ) : TrigAndExpLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  let A := real
  ⟨A.sin, A.cos, A.sq, A.cos_two, A.sin_two, A.sin_add, A.cos_add, A.tan_eq, A.cot_eq, A.sec_eq,
    A.csc_eq, A.tan_ne, A.sec_ne, A.cot_ne, A.csc_ne, A.tan_of, A.sec_of, A.cot_of, A.csc_of,
    A.exp, A.exp_ne, A.exp_add, A.sinh, A.cosh, A.hsq, A.sinh_def, A.cosh_def, A.half, A.sinh_exp,
    A.cosh_exp, A.exp_neg, A.tanh_eq, A.coth_eq, A.sech_eq, A.csch_eq, A.tanh_ne, A.sech_ne,
    A.coth_ne, A.csch_ne, A.tanh_of, A.sech_of, A.coth_of, A.csch_of⟩

theorem TrigAndExpLaws.complexWithHeads (E : HeadInterpretation ℂ) : TrigAndExpLaws (FieldInterpretation.complex.withHeadInterpretation E) :=
  let A := complex
  ⟨A.sin, A.cos, A.sq, A.cos_two, A.sin_two, A.sin_add, A.cos_add, A.tan_eq, A.cot_eq, A.sec_eq,
    A.csc_eq, A.tan_ne, A.sec_ne, A.cot_ne, A.csc_ne, A.tan_of, A.sec_of, A.cot_of, A.csc_of,
    A.exp, A.exp_ne, A.exp_add, A.sinh, A.cosh, A.hsq, A.sinh_def, A.cosh_def, A.half, A.sinh_exp,
    A.cosh_exp, A.exp_neg, A.tanh_eq, A.coth_eq, A.sech_eq, A.csch_eq, A.tanh_ne, A.sech_ne,
    A.coth_ne, A.csch_ne, A.tanh_of, A.sech_of, A.coth_of, A.csch_of⟩

/-- Sine and cosine have strict derivatives. -/
structure TrigStrictDerivativeLaws (I : FieldInterpretation 𝕜) : Prop where
  sin : ∀ u, HasStrictDerivAt I.sin (I.cos u) u
  cos : ∀ u, HasStrictDerivAt I.cos (-I.sin u) u

theorem TrigStrictDerivativeLaws.realWithHeads (E : HeadInterpretation ℝ) : TrigStrictDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨Real.hasStrictDerivAt_sin, Real.hasStrictDerivAt_cos⟩

theorem TrigStrictDerivativeLaws.complexWithHeads (E : HeadInterpretation ℂ) : TrigStrictDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨Complex.hasStrictDerivAt_sin, Complex.hasStrictDerivAt_cos⟩

/-! ### Substitutions -/

theorem hasStrictDerivAt_affine (a b t : 𝕜) : HasStrictDerivAt (fun v => a + b * v) b t := by
  simpa using ((hasStrictDerivAt_id t).const_mul b).const_add a

/-- The derivative of `tan(e + f x)`, written with the tangent. -/
theorem TrigStrictDerivativeLaws.hasStrictDerivAt_tan_linear (S : TrigStrictDerivativeLaws I) (A : TrigAndExpLaws I) {e f t : 𝕜}
    (h : I.tanDefined (e + f * t)) :
    HasStrictDerivAt (fun v => I.tan (e + f * v)) (f * (1 + I.tan (e + f * t) ^ 2)) t := by
  have hc := A.tan_ne _ h
  have hl := hasStrictDerivAt_affine e f t
  have := ((S.sin _).comp t hl).mul ((hasStrictDerivAt_inv hc).comp t ((S.cos _).comp t hl))
  simp only [A.tan_eq]
  refine this.congr_deriv ?_
  simp only [Function.comp]
  field_simp

/-- The derivative of `cot(e + f x)`, written with the cotangent. -/
theorem TrigStrictDerivativeLaws.hasStrictDerivAt_cot_linear (S : TrigStrictDerivativeLaws I) (A : TrigAndExpLaws I) {e f t : 𝕜}
    (h : I.fnDefined .cot (e + f * t)) :
    HasStrictDerivAt (fun v => I.fn .cot (e + f * v)) (-(f * (1 + I.fn .cot (e + f * t) ^ 2))) t := by
  have hc := A.cot_ne _ h
  have hl := hasStrictDerivAt_affine e f t
  have := ((S.cos _).comp t hl).mul ((hasStrictDerivAt_inv hc).comp t ((S.sin _).comp t hl))
  simp only [A.cot_eq]
  refine this.congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

theorem TrigAndExpLaws.one_add_tan_sq (A : TrigAndExpLaws I) {u : 𝕜} (h : I.tanDefined u) :
    1 + I.tan u ^ 2 = I.fn .sec u ^ 2 := by
  have hc := A.tan_ne _ h
  rw [A.tan_eq, A.sec_eq]
  field_simp
  linear_combination A.sq u

theorem TrigAndExpLaws.one_add_tan_sq_ne_zero (A : TrigAndExpLaws I) {u : 𝕜} (h : I.tanDefined u) :
    1 + I.tan u ^ 2 ≠ 0 := by
  rw [A.one_add_tan_sq h, A.sec_eq]
  exact pow_ne_zero 2 (inv_ne_zero (A.tan_ne _ h))

theorem TrigAndExpLaws.one_add_cot_sq_ne_zero (A : TrigAndExpLaws I) {u : 𝕜} (h : I.fnDefined .cot u) :
    1 + I.fn .cot u ^ 2 ≠ 0 := by
  have hs := A.cot_ne _ h
  have : 1 + I.fn .cot u ^ 2 = (I.sin u)⁻¹ ^ 2 := by
    rw [A.cot_eq]
    field_simp
    linear_combination A.sq u
  rw [this]
  exact pow_ne_zero 2 (inv_ne_zero hs)

theorem TrigAndExpLaws.sec_defined_iff_tan (A : TrigAndExpLaws I) {u : 𝕜} :
    I.fnDefined .sec u ↔ I.tanDefined u :=
  ⟨fun h => A.tan_of _ (A.sec_ne _ h), fun h => A.sec_of _ (A.tan_ne _ h)⟩

end OSR.FractionalPower
