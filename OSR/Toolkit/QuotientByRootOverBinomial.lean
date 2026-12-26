module

public import OSR.Toolkit.QuotientByRootForEveryExponent
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# `(a + b x^n)^p/(c + d x^n)` with `y = x/(a + b x^n)^(1/n)` for every exponent `n`

For `n p + 1 = 0`, RUBI writes `∫ (a + b x^n)^p/(c + d x^n) dx = ∫ 1/(c - (b c - a d) y^n) dy`.

* `InterpretationLaws.quotient_by_root_over_binomial_substitution`: the rule wherever `y^n = x^n/(a + b x^n)`;
* `exists_pos_of_real_binomial_pos_and_ne`: over ℝ the cut `a + b x^n > 0` leaves a point where `c + d x^n` is not 0;
* `not_substitutionHoldsForAllExponents_of_new_integrand_undefined`: a substitution rule is wrong where its new integrand has no value at `y`;
* `not_substitution_over_binomial_of_negative_quotient`: over ℂ the rule fails where `y` lies on the cut.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(a + b x^n)^p/(c + d x^n)`. -/
def binomialPowerOverBinomial : Expr :=
  .app2 .mul (.pow binomialInX (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))

/-- `1/(c - (b c - a d) y^n)` with `x` for `y`. -/
def oneOverSubstitutedBinomial : Expr :=
  .app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.var "n")))) (.int (-1)))

/-- **`∫ (a + b x^n)^p/(c + d x^n) dx = ∫ 1/(c - (b c - a d) y^n) dy`** for `y = x/(a + b x^n)^(1/n)` and `n p + 1 = 0`, wherever `y^n = x^n/(a + b x^n)`. -/
theorem InterpretationLaws.quotient_by_root_over_binomial_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ binomialPowerOverBinomial ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ binomialPowerOverBinomial)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "a" ≠ 0 ∧ env "n" ≠ 0 ∧ env "n" * env "p" + 1 = 0 ∧
      ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined (env "a" + env "b" * P.pow v (env "n")) (env "p") →
        P.powDefined (env "a" + env "b" * P.pow v (env "n")) (env "n")⁻¹ ∧
          P.powDefined (v * (P.pow (env "a" + env "b" * P.pow v (env "n")) (env "n")⁻¹)⁻¹) (env "n") ∧
            P.pow (v * (P.pow (env "a" + env "b" * P.pow v (env "n")) (env "n")⁻¹)⁻¹) (env "n") = P.pow v (env "n") * (env "a" + env "b" * P.pow v (env "n"))⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.var "I1") [("I1", oneOverSubstitutedBinomial)] [("I1", quotientByRoot)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  have hF1 : ∀ v, TermIsDefined I P (Function.update env "x" v) F' → _ := fun v h => hF' _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ F').2.2 h)
  have hv1 : ∀ ρ, exprValue I P ρ F' = _ := fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ F').1.symm.trans (hv ρ)
  obtain ⟨a0, n0, hnp, hs⟩ := hs env hc
  simp only [hv1, binomialPowerOverBinomial, oneOverSubstitutedBinomial, quotientByRoot, binomialInX] at hF1 ⊢
  read_rule at hF1 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hF1 hs n0 a0 hnp ⊢
  simp only [one_mul]
  refine ⟨1, fun v => v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹, fun v => rfl, fun t hF => ?_⟩
  have hF := (hF.mono fun v h => hF1 _ h).self_of_nhds
  obtain ⟨⟨⟨h1, h2⟩, -, h3⟩, hq⟩ := hF
  obtain ⟨k1, k2, k3⟩ := hs t hq h1 h2
  have w0 := L.pow.ne_zero _ _ h2
  have R0 := L.alg.ne_zero _ _ k1
  have hd := L.hasStrictDerivAt_quotient_by_root (a := a) (b := b) n0 h1 k1
  have hp : p + n⁻¹ = 0 := by field_simp; linear_combination hnp
  have e1 : P.pow (a + b * P.pow t n) p * P.pow (a + b * P.pow t n) n⁻¹ = 1 := by
    rw [← (L.alg.add _ _ _ h2 k1).2, hp]; simpa using L.pow.pow_int (a + b * P.pow t n) 0
  have e2 : c + -1 * (b * c + -1 * a * d) * (P.pow t n * (a + b * P.pow t n)⁻¹) = a * (c + d * P.pow t n) * (a + b * P.pow t n)⁻¹ := by
    generalize P.pow t n = X at w0 ⊢
    field_simp
    ring
  dsimp only
  rw [k3, e2]
  refine ⟨_, ⟨⟨h1, n0, .inr k1⟩, R0⟩, hd, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero w0),
    ⟨k2, mul_ne_zero (mul_ne_zero a0 h3) (inv_ne_zero w0)⟩, ?_, fun z => (one_mul z).symm⟩
  generalize P.pow (a + b * P.pow t n) p = A at e1 ⊢
  generalize P.pow (a + b * P.pow t n) n⁻¹ = R at e1 R0 ⊢
  generalize a + b * P.pow t n = W at w0 ⊢
  generalize c + d * P.pow t n = D at h3 ⊢
  rw [eq_inv_of_mul_eq_one_left e1]
  field_simp

/-- Over ℝ, for `a > 0` or `b > 0` and `n ≠ 0`, there is a point `x > 0` near which `a + b x^n` is positive and `c + d x^n` is not 0, unless `c = d = 0`. -/
theorem exists_pos_of_real_binomial_pos_and_ne {a b c d n : ℝ} (n0 : n ≠ 0) (hab : 0 < a ∨ 0 < b) (hcd : c ≠ 0 ∨ d ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < a + b * v ^ n ∧ c + d * v ^ n ≠ 0 := by
  obtain ⟨s, hs, h⟩ := exists_pos_of_real_binomial_pos n0 hab
  have k : ∀ r : ℝ, 0 < r → c + d * r ^ n ≠ 0 → ∀ᶠ v in 𝓝 r, c + d * v ^ n ≠ 0 := fun r hr h1 =>
    (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl hr.ne')))).eventually_ne h1
  by_cases h0 : c + d * s ^ n = 0
  · have d0 : d ≠ 0 := fun hd => by rw [hd, zero_mul, add_zero] at h0; exact hcd.elim (· h0) (· hd)
    obtain ⟨r, h1, h2⟩ := ((h.eventually_nhds.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[≠] s, r ∈ ({s}ᶜ : Set ℝ))).exists
    have hr := h1.self_of_nhds.1
    have h3 : c + d * r ^ n ≠ 0 := fun h3 => h2 (by
      have h4 : r ^ n = s ^ n := mul_left_cancel₀ d0 (by linarith)
      exact (Real.rpow_left_inj hr.le hs.le n0).1 h4)
    exact ⟨r, hr, by filter_upwards [h1, k r hr h3] with v h5 h6 using ⟨h5.1, h5.2, h6⟩⟩
  · exact ⟨s, hs, by filter_upwards [h, k s hs h0] with v h5 h6 using ⟨h5.1, h5.2, h6⟩⟩

/-- A substitution rule with one integral is wrong where its integrand has a value near `t` and its new integrand has none at the new variable's value. -/
theorem not_substitutionHoldsForAllExponents_of_new_integrand_undefined {x n : String} {cs : List Condition} {F G H g : Expr} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F)
    (hH : ¬DefinedWithPowers I P (Function.update env x (evalWithPowers I P (Function.update env x t) g)) H) :
    ¬SubstitutionHoldsForAllExponents I P x cs F G [(n, H)] [(n, g)] := fun h => by
  have h1 := ((h env hc t hF).1 (n, H) (List.mem_singleton_self _)).2.self_of_nhds
  simp only [substitutedValueAtWithPowers, List.lookup_cons, beq_self_eq_true] at h1
  exact hH h1

/-- Over ℂ at `a = c = 1`, `b = -1`, `d = 0`, `n = 1/2`, `p = -2`, `x = i/2`: there `x^(1/2) = (1 + i)/2` and `(1 - x^(1/2))^2 = -i/2`, so `y = -1`, and `y^(1/2)` has no value. -/
theorem not_substitution_over_binomial_of_negative_quotient {E : HeadInterpretation ℂ} {cs : List Condition} {F G : Expr} (env : String → ℂ)
    (henv : env "a" = 1 ∧ env "b" = -1 ∧ env "n" = (2 : ℂ)⁻¹)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hF : ∀ v ∈ Complex.slitPlane, 1 + -1 * v ^ (2 : ℂ)⁻¹ ≠ 0 → TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F) :
    ¬SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F G
      [("I1", oneOverSubstitutedBinomial)] [("I1", quotientByRoot)] := by
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨ha, hb, hn⟩ := henv
  have hx : Complex.I / 2 ∈ Complex.slitPlane := .inr (by simp)
  have hr : (Complex.I / 2) ^ (2 : ℂ)⁻¹ = (1 + Complex.I) / 2 := by
    have h1 : Complex.I / 2 = ((1 + Complex.I) / 2) ^ 2 := by linear_combination (-1 / 4 : ℂ) * Complex.I_sq
    rw [h1, Complex.sq_cpow_two_inv (by simp)]
  have hw : (1 : ℂ) + -1 * (Complex.I / 2) ^ (2 : ℂ)⁻¹ = (1 - Complex.I) / 2 := by rw [hr]; ring
  have hw0 : (1 - Complex.I) / 2 ≠ 0 := fun h => by simpa using congrArg Complex.re h
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined env (Complex.I / 2) hc ?_ fun h => ?_
  · have k : ContinuousAt (fun v : ℂ => 1 + -1 * v ^ (2 : ℂ)⁻¹) (Complex.I / 2) :=
      continuousAt_const.add (continuousAt_const.mul (continuousAt_id.cpow continuousAt_const hx))
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx, k.eventually_ne (by rw [hw]; exact hw0)] with v h1 h2
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hF v h1 h2)
  · have hy : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" (Complex.I / 2)) quotientByRoot = -1 := by
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      simp only [quotientByRoot, binomialInX]
      read_rule
      simp only [ha, hb, hn, one_mul, inv_inv]
      change Complex.I / 2 * ((1 + -1 * (Complex.I / 2) ^ (2 : ℂ)⁻¹) ^ (2 : ℂ))⁻¹ = -1
      rw [hw, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      have h3 : ((1 - Complex.I) / ((2 : ℕ) : ℂ)) ^ 2 = -(Complex.I / 2) := by push_cast; linear_combination (1 / 4 : ℂ) * Complex.I_sq
      rw [h3, inv_neg, mul_neg]
      exact congrArg Neg.neg (mul_inv_cancel₀ (by simp))
    rw [hy] at h
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [oneOverSubstitutedBinomial] at h
    read_rule at h
    simp only [hn] at h
    have h3 : ¬(PowerExtension.complexWithHeads E).powDefined (-1) (2 : ℂ)⁻¹ := fun h => by
      rcases h with h | ⟨-, k, hk⟩
      · rcases h with h | h <;> norm_num at h
      · exact two_inv_ne_int k hk
    exact h3 h.1

end OSR.Toolkit
