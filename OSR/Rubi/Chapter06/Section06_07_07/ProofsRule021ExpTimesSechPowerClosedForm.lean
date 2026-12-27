module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: `F^(c (a + b x)) sech(d + e x)^n` for integer `n`, over ℝ and off the cut of `₂F₁` over ℂ -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedForm_result_hasDerivAt_integrand [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) (pos : ∀ B : 𝕜, I.lt 0 B → ¬IsNonpositiveInteger B)
    (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    ∀ env : String → 𝕜, (∀ c ∈ rubi06_07_07Rule021ExpTimesSechPowerClosedForm.conditions, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi06_07_07Rule021ExpTimesSechPowerClosedForm.body) →
      (∀ᶠ v in 𝓝 t, Off (-I.exp (2 * (env "d" + env "e" * v)))) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi06_07_07Rule021ExpTimesSechPowerClosedForm.result) ∧
        HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi06_07_07Rule021ExpTimesSechPowerClosedForm.result)
          (evalWithPowers I P (Function.update env "x" t) rubi06_07_07Rule021ExpTimesSechPowerClosedForm.body) t := by
  intro env hcs t hF off
  simp [rubi06_07_07Rule021ExpTimesSechPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨j, rfl⟩, he, hB⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have lF : I.lnDefined Fb := by tauto
  have hB' : ¬IsNonpositiveInteger (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) :=
    hB.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => pos _ h.2
  have e1 : e * j + b * c * I.ln Fb = (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) * (2 * e) := by
    field_simp
  have hD : e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hB' ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 he)
  obtain ⟨hF1, hF2, -⟩ := hF
  refine ⟨⟨⟨⟨K.int_defined _ _ h20, hF1⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
    off.mono fun v hv => .inl ⟨by ring, hB', .inl hv⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have d1 := (C.exp (j * (d + e * t))).comp t (hl.const_mul (j : 𝕜))
  have d2 := (C.exp (2 * (d + e * t))).comp t (hl.const_mul (2 : 𝕜))
  have d3 := (A.const_base Fb (c * (a + b * t)) lF).comp t
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  have h := (H.hasDerivAt_factor_mul (a := j) (p := -j) (ρ := 2 * e)
    (c := 1 + j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹))
    (y := fun v => I.exp (j * (d + e * v)) * P.pow Fb (c * (a + b * v)))
    (z := fun v => -I.exp (2 * (d + e * v))) hB' (by ring) rfl off.self_of_nhds
    ((d1.fun_mul d3).congr_deriv (by
      simp only [Function.comp]
      linear_combination I.exp (j * (d + e * t)) * P.pow Fb (c * (a + b * t)) * e1))
    (d2.fun_neg.congr_deriv (by ring))).const_mul
      (P.pow 2 j * (e * j + b * c * I.ln Fb)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e3 : I.exp (2 * (d + e * t)) = I.exp (d + e * t) ^ 2 := by rw [two_mul, C.exp_add, sq]
  have hs := C.sech_ne _ hF2.self_of_nhds
  have E0 := C.exp_ne (d + e * t)
  rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, sub_neg_eq_add, C.sech_eq, C.cosh_exp, e3, ex]
  rw [C.cosh_exp] at hs
  generalize I.exp (d + e * t) = E at *
  have e4 : (E + E⁻¹) * 2⁻¹ = (1 + E ^ 2) * (2 * E)⁻¹ := by field_simp; ring
  rw [e4] at hs ⊢
  have e5 := left_ne_zero_of_mul hs
  rw [mul_inv, inv_inv, mul_zpow, mul_zpow, inv_zpow, zpow_neg, ← e1]
  field_simp

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads rubi06_07_07Rule021ExpTimesSechPowerClosedForm .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hc t hF => rubi06_07_07Rule021ExpTimesSechPowerClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads]) hE) (TrigAndExpLaws.realWithHeads E)
    (fun B hB => not_isNonpositiveInteger_iff.2 fun k hk => by
      have h1 : 0 < B := hB
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)
    (fun k u => show Real.exp (k * u) = Real.exp u ^ k by
      rw [mul_comm, Real.exp_mul, Real.rpow_intCast]) env hc t hF
    (.of_forall fun _ => (neg_lt_zero.2 (Real.exp_pos _)).trans one_pos)⟩

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule021ExpTimesSechPowerClosedForm.conditions rubi06_07_07Rule021ExpTimesSechPowerClosedForm.body rubi06_07_07Rule021ExpTimesSechPowerClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule021ExpTimesSechPowerClosedForm] at hc'
  simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedForm, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rubi06_07_07Rule021ExpTimesSechPowerClosedForm], (hasNonzeroDerivativeNear_exp t (1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.1)).congr fun v => by
        slope_values [rubi06_07_07Rule021ExpTimesSechPowerClosedForm]
        rw [one_mul]; exact congrArg (fun y => 1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of `₂F₁`, over ℂ. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads rubi06_07_07Rule021ExpTimesSechPowerClosedForm .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi06_07_07Rule021ExpTimesSechPowerClosedForm]) (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads, Heads.hypergeometric2F1])
    (fun E _ => rubi06_07_07Rule021ExpTimesSechPowerClosedForm_branch_cuts_thin_complex E) fun E hE env hc t hF hS =>
    rubi06_07_07Rule021ExpTimesSechPowerClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads]) hE) (TrigAndExpLaws.complexWithHeads E)
      (fun B hB => not_isNonpositiveInteger_iff.2 fun k hk => by
        have h1 : 0 < B.re := hB.2.2
        have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
        have h3 := congrArg Complex.re hk
        simp at h3
        linarith)
      (fun k u => Complex.exp_int_mul u k) env hc t hF
      (hS.mono fun v hv => by
        have := hv _ (List.mem_singleton.2 rfl)
        simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, sub_neg_eq_add] using this)

end

end OSR.Rubi
