module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules058To068
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_03.ProofsRules059To091AndUnreleasedRule107OfExpOfSquareOfLinearInLogOfLinearPowerByRewriting
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Complex hypergeometric antiderivative of one exponential binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def expBinomial2F1ComplexConditions : List Condition :=
  let first := Expr.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))
  let rate := Expr.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))
  let beta := Expr.app2 .mul first (.pow rate (.int (-1)))
  [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.nint beta) (.gt beta (.int 0)), .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "F") (.int 1), .defined (.app1 .ln (.var "G"))]

/-- The exponent can be integral; the second hypergeometric parameter must avoid its poles. -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain : CalculusRule := { rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate with
  id := "integration.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain"
  conditions := expBinomial2F1ComplexConditions
  offCutComplex := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.offCutComplex }

noncomputable def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.heads : List HeadSemantics := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G₂ : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The antiderivative away from the hypergeometric cut. -/
private theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P G₂ fun z => Off (1 - z)) (hOff : ∀ z, Off z → ∀ p, P.powDefined z p)
    (hpos : ∀ q, I.lt 0 q → ¬IsNonpositiveInteger q)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.body ∧
      ∀ e ∈ rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
        Off (evalWithPowers I P (Function.update env "x" v) e)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.result)
        (evalWithPowers I P (Function.update env "x" t) rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.body) t := by
  simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm, expBinomial2F1ComplexConditions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, K.pow_neg_one, I.toInt?_eq,
    -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d,
    env "p" = p at *
  obtain ⟨hp, hq, ha, hd, he, h1, hG⟩ := hcs
  have hX : IsExponentialBase I P F := B.lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id c d t).const_mul e) (mul_ne_zero he hd)
    (hF.mono fun v h => h.1.2.1)
  have hL := B.ln_ne _ hX.1 h1
  have hρ : d * e * I.ln F ≠ 0 := mul_ne_zero (mul_ne_zero hd he) hL
  have hN : ¬IsNonpositiveInteger ((g * h * I.ln G) * (d * e * I.ln F)⁻¹) := by
    rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
    · exact Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast hq
    · exact hpos _ hq
  have hS : g * h * I.ln G ≠ 0 := fun h => hN (by rw [h, zero_mul]; exact ⟨0, by simp⟩)
  have hz : ∀ v, 1 - -(b * a⁻¹ * P.pow F (e * (c + d * v))) = 1 + b * a⁻¹ * P.pow F (e * (c + d * v)) :=
    fun v => sub_neg_eq_add _ _
  have hdom : ∀ v, Off (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) → Hypergeometric2F1Domain
      (fun z => Off (1 - z)) (-p) ((g * h * I.ln G) * (d * e * I.ln F)⁻¹)
      ((g * h * I.ln G) * (d * e * I.ln F)⁻¹ + 1)
      (-(b * a⁻¹ * P.pow F (e * (c + d * v)))) := fun v h => .inl ⟨rfl, hN, .inl (show Off (1 - _) by rwa [hz])⟩
  have hy : ∀ v, a + b * P.pow F (e * (c + d * v)) = a * (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) :=
    fun v => by field_simp
  have deriv_exp := hX.hasDerivAt_pow C ((hasDerivAt_const_add_const_mul_id c d t).const_mul e)
  have main := H.hasDerivAt_factor_mul (a := -p) (p := p) (ρ := d * e * I.ln F) hN rfl (neg_neg p).symm
    (z := fun v => -(b * a⁻¹ * P.pow F (e * (c + d * v)))) (t := t)
    (by simpa only [hz] using hF.self_of_nhds.2.2)
    ((B.hasDerivAt_pow_comp C ((hasDerivAt_const_add_const_mul_id f g t).const_mul h)
      (hF.mono fun v h => h.1.1)).congr_deriv (by field_simp)) ((deriv_exp.const_mul (b * a⁻¹)).fun_neg.congr_deriv (by ring))
  have hap : ∀ v, P.powDefined (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) p →
      P.powDefined (a + b * P.pow F (e * (c + d * v))) p → P.powDefined a p ∧
        P.pow (a + b * P.pow F (e * (c + d * v))) p =
          P.pow a p * P.pow (1 + b * a⁻¹ * P.pow F (e * (c + d * v))) p := fun v h2 h3 => by
    rw [hy] at h3 ⊢
    exact A.mul_base _ _ _ (hp.imp_left id) h3 h2
  have ⟨⟨hg, hh⟩, hlG⟩ : (g ≠ 0 ∧ h ≠ 0) ∧ I.ln G ≠ 0 := by
    simpa only [ne_eq, mul_eq_zero, not_or] using hS
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · simp [-mul_inv_rev, hL, hap v (hOff _ h.2.2 p) h.1.2.2, h.1.1, h.2.1, hG, ha, hd, he, hX.1, hg, hh, hlG, hdom v h.2.2]
  refine (main.const_mul (P.pow a p * (g * h * I.ln G)⁻¹)).congr_deriv ?_ |>.congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [(hap t (hOff _ hF.self_of_nhds.2.2 p) hF.self_of_nhds.1.2.2).2, sub_neg_eq_add]
    field_simp [hg, hh, hlG]
  · ring

private theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.conditions rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.body rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.offCutComplex := by
  intro env hc t hF
  let K := PowerDerivativeLaws.complexWithHeads E
  by_cases hb : env "b" = 0
  · exact (hF.mono fun u hu => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hu, by
      simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm,
        rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate, DefinedWithPowers,
        evalWithPowers, K.pow_neg_one, hb] at hu ⊢
      have ha : env "a" ≠ 0 := by
        have hc' := hc (.ne (.var "a") (.int 0)) (by simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain, expBinomial2F1ComplexConditions])
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc'
      exact ⟨.inl ha, hu.2.1⟩⟩).eventually_nhds.frequently
  · have aux : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) "x" (.ne (.var "b") (.int 0) :: rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.conditions)
        rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.body rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.offCutComplex :=
      branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm, expBinomial2F1ComplexConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hcs hF ⊢
      generalize env "a" = a, env "b" = b, env "F" = F, env "e" = e, env "c" = c, env "d" = d at *
      obtain ⟨hb, -, -, ha, hd, he, h1, -⟩ := hcs
      exact ⟨hF.mono fun v h => ⟨.inl ha, h.2.1⟩, Section02_03.hasNonzeroDerivativeNear_one_add_exp E (mul_ne_zero hb (inv_ne_zero ha)) h1
        (fun v => (hasDerivAt_const_add_const_mul_id c d v).const_mul e) (mul_ne_zero he hd) (hF.mono fun v h => h.2.1)⟩
    exact aux env (fun c h => by
      rcases List.mem_cons.1 h with rfl | h
      · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hb
      · exact hc c h) t hF

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.heads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads, Heads.hypergeometric2F1], fun E hE =>
    ⟨rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain_thin E,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E) (.complex (by simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads]) hE) (fun _ h _ => .inl h)
      (fun q hq ⟨m, hm⟩ => by
        have := hq.2.2
        simp [hm] at this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))⟩⟩

open OSR.Calculus in
/-- `rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomainWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.withConstantsOffCut with id := "integration.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomainWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomainWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomainWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.heads

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomainWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomainWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomainWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads] <;> decide) rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithComplexHypergeometricDomain_holds_off_all_cuts

end OSR.Rubi
