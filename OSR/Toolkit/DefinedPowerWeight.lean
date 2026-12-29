module

public import OSR.Toolkit.PowerWeight

@[expose] public section

/-! # Logarithmic substitutions with a directly defined power weight -/

namespace OSR.FractionalPower

open OSR OSR.Calculus

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {x N c₀ n₀ : String} {cs : List Condition} {F F₁ H₁ Me Ce re : Expr}
  {c n r C v : 𝕜} {M : 𝕜 → 𝕜}
  (K : PowerDerivativeLaws I P) (G : PowerAlgebraLaws I P)
include K G


/-- `M / (C (c v ^ n) ^ r)` has derivative `0` if `M' = r n M / v`. -/
private theorem hasDerivAt_weight_div_defined_scaled_power_zero (hv : P.powDefined v n) (hd : P.powDefined (c * P.pow v n) r)
    (hM : HasDerivAt M (r * n * v⁻¹ * M v) v) :
    HasDerivAt (fun w => M w * (C * P.pow (c * P.pow w n) r)⁻¹) 0 v := by
  have hw0 := K.ne_zero _ _ hd
  have h1 := (K.deriv _ _ hd).comp v (hasStrictDerivAt_mul_pow K hv c).hasDerivAt
  have h0 := G.ne_zero _ _ hd
  by_cases hC : C = 0
  · simpa [hC] using hasDerivAt_const v (0 : 𝕜)
  have h2 := hM.mul ((h1.const_mul C).inv (mul_ne_zero hC h0))
  refine h2.congr_deriv ?_
  have hp := K.pow_add_int (c * P.pow v n) r (-1) hw0
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, zpow_neg_one] at hp
  simp only [Function.comp_apply, hp]
  have := K.ne_zero _ _ hv
  change _ * (C * P.pow (c * P.pow v n) r)⁻¹ + M v * (-_ / (C * P.pow (c * P.pow v n) r) ^ 2) = 0
  generalize P.pow (c * P.pow v n) r = R at *
  generalize c * P.pow v n = W at *
  field_simp
  ring

omit G in

/-- The factor `(C (c x ^ n) ^ r)⁻¹`. -/
private theorem evalWithPowers_inv_defined_weight {A : String → 𝕜} {Ce re : Expr} (hx : A x = v) (hc : A c₀ = c) (hn : A n₀ = n)
    (hC : DefinedWithPowers I P A Ce ∧ evalWithPowers I P A Ce = C) (hC0 : C ≠ 0)
    (hr : DefinedWithPowers I P A re ∧ evalWithPowers I P A re = r) (hv : P.powDefined v n)
    (hd : P.powDefined (c * P.pow v n) r) (h0 : P.pow (c * P.pow v n) r ≠ 0) :
    DefinedWithPowers I P A (.pow (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) (.int (-1))) ∧
      evalWithPowers I P A (.pow (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) (.int (-1))) =
        (C * P.pow (c * P.pow v n) r)⁻¹ := by
  have e₁ : evalWithPowers I P A (powerArg x c₀ n₀) = c * P.pow v n := by simp only [evalWithPowers, hx, hc, hn]
  have e₂ : evalWithPowers I P A (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) =
      C * P.pow (c * P.pow v n) r := by
    rw [← hC.2, ← hr.2, ← e₁]; rfl
  have := inv_term K (A := A) (e := .app2 .mul Ce (.pow (powerArg x c₀ n₀) re))
    ⟨hC.1, ⟨trivial, trivial, trivial, .inr (by simpa only [evalWithPowers, hx, hn] using hv)⟩, hr.1,
      .inr (by rw [e₁, hr.2]; exact hd)⟩ (e₂ ▸ mul_ne_zero hC0 h0)
  rwa [e₂] at this

/-- `y = c x ^ n` in an integrand containing `ln (c x ^ n)`, when the
written power of the new coordinate is defined wherever its logarithm has a value.
In particular an integral weight does not require the logarithm to be differentiable. -/
theorem LogarithmicWeightSubstitution.power_of_weight_defined (hN : N ≠ x) (hc : c₀ ≠ x) (hn : n₀ ≠ x) (hc' : c₀ ≠ N) (hn' : n₀ ≠ N)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      ∃ C r M, LogarithmicWeightSubstitution I P env x N c₀ n₀ F F₁ Me Ce re C r M ∧
        ∀ u, I.lnDefined u → P.powDefined u r)
    (hF₁ : ∀ A, DefinedWithPowers I P A F → DefinedWithPowers I P A F₁)
    (ho : (Expr.app1 .ln (powerArg x c₀ n₀)).occurs F₁ = true)
    (hA : ∀ A B : String → 𝕜, (∀ m, m ≠ x → B m = A m) →
      EqualValues I P A B (.app1 .ln (powerArg x c₀ n₀)) (.app1 .ln (.var x)) → EqualValues I P A B F₁ H₁) :
    SubstitutionHoldsForAllExponents I P x cs F
      (.app2 .mul (.app2 .mul Me (.pow (.app2 .mul Ce (.pow (powerArg x c₀ n₀) re)) (.int (-1))))
        (.var N))
      [(N, .app2 .mul (.pow (.var x) (.app2 .add re (.app2 .mul (.int (-1)) (.int 1)))) H₁)]
      [(N, powerArg x c₀ n₀)] := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero hN fun env hcs => ?_
  obtain ⟨C, r, M, h, weightDefined⟩ := h env hcs
  refine ⟨fun w => M w * (C * P.pow (env c₀ * P.pow w (env n₀)) r)⁻¹,
    fun w => env c₀ * P.pow w (env n₀), fun v hF => ?_⟩
  obtain ⟨hv, hw⟩ := pow_and_ln_defined_of_ln_occurs K hn hc ho (hF₁ _ hF)
  have hv0 := K.ne_zero _ _ hv
  have hd := weightDefined _ hw
  have hW0 := K.ne_zero _ _ hd
  have hR := G.ne_zero _ _ hd
  obtain ⟨hM, hMe, eF⟩ := h.at_point v hv0 hF
  obtain ⟨hH, eH⟩ := hA (Function.update env x v) (Function.update env x (env c₀ * P.pow v (env n₀)))
    (fun m h => by rw [Function.update_of_ne h, Function.update_of_ne h])
    (fun _ => ⟨⟨trivial, by simpa only [evalWithPowers, Function.update_self] using hw⟩, by
      simp only [evalWithPowers, Function.update_self, Function.update_of_ne hn, Function.update_of_ne hc]⟩)
    (hF₁ _ hF)
  have hp := evalWithPowers_pow_sub_one K (x := x) (A := Function.update env x (env c₀ * P.pow v (env n₀)))
    (h.exponent _ fun _ h _ => Function.update_of_ne h ..)
    (by rw [Function.update_self]; exact hd)
  refine ⟨hasDerivAt_weight_div_defined_scaled_power_zero K G hv hd hM, ⟨⟨trivial, trivial, trivial, .inr ?_⟩, ?_⟩,
    fun E hE hx => ?_, ⟨hp.1, hH⟩, _, hasStrictDerivAt_mul_pow K hv (env c₀),
    mul_ne_zero (mul_ne_zero h.n_ne hW0) (inv_ne_zero hv0), ?_⟩
  · simpa only [evalWithPowers, Function.update_self, Function.update_of_ne hn] using hv
  · simp only [evalWithPowers, Function.update_self, Function.update_of_ne hn, Function.update_of_ne hc]
  · obtain ⟨d, e⟩ := evalWithPowers_inv_defined_weight K hx (hE _ hc hc') (hE _ hn hn') (h.coefficient E hE) h.C_ne
      (h.exponent E hE) hv hd hR
    obtain ⟨d', e'⟩ := hMe E hE hx
    exact ⟨⟨d', d⟩, congrArg₂ (· * ·) e' e⟩
  · refine eF.trans (Eq.trans ?_ (congrArg (fun z => _ * (z * _))
      (congrArg₂ (· * ·) hp.2 eH).symm))
    have := h.C_ne
    simp only [Function.update_self]
    generalize P.pow (env c₀ * P.pow v (env n₀)) r = R at *
    generalize env c₀ * P.pow v (env n₀) = W at *
    field_simp

end OSR.FractionalPower
