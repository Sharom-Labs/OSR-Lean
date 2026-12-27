module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules058To068
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! Real hypergeometric antiderivatives of exponential binomials. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Parameter tests for the written quotients and the domain of the hypergeometric head. -/
def expBinomial2F1RealConditions (two : Bool) : List Condition :=
  let first := Expr.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))
  let slope := if two then .app2 .add first (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H"))) else first
  let rate := Expr.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))
  let beta := Expr.app2 .mul slope (.pow rate (.int (-1)))
  let p := Expr.var "p"
  let a := Expr.var "a"
  let same := Condition.ge (.app2 .mul (.var "b") (.pow a (.int (-1)))) (.int 0)
  [.defined (.app1 .ln (.var "G"))] ++ (if two then [.defined (.app1 .ln (.var "H"))] else []) ++
  [.defined (.app1 .ln (.var "F")), .ne (.var "F") (.int 1), .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0), .ne slope (.int 0), .ne a (.int 0),
    .or (.nint beta) (.gt beta (.int 0)), .or (.int p) (.gt a (.int 0)),
    .or (.nint p) (.or same (.ge p (.int 0)))]

private theorem exp_binomial_hypergeometric_real_domain {a b p w : ℝ} (ha : a ≠ 0) (hw : 0 < w)
    (hp : (∃ k : ℤ, p = k) ∨ 0 < a)
    (hc : (∀ k : ℤ, p ≠ k) ∨ 0 ≤ b * a⁻¹ ∨ 0 ≤ p)
    (hU : 0 < a + b * w ∨ a + b * w ≠ 0 ∧ ∃ k : ℤ, p = k) :
    let z := -(b * a⁻¹ * w)
    (0 < 1 - z ∨ 1 - z ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (z < 1 ∨ IsNonpositiveInteger (-p)) ∧
      (a + b * w) ^ p = a ^ p * (1 - z) ^ p := by
  dsimp only
  have e : 1 - -(b * a⁻¹ * w) = (a + b * w) * a⁻¹ := by field_simp; ring
  have h0 : 1 - -(b * a⁻¹ * w) ≠ 0 := by
    rw [e]
    exact mul_ne_zero (hU.elim ne_of_gt And.left) (inv_ne_zero ha)
  have hk : (0 < a ∧ 0 < a + b * w) ∨ ∃ k : ℤ, p = k := by
    by_cases h : ∃ k : ℤ, p = k
    · exact .inr h
    · exact .inl ⟨hp.resolve_left h, hU.resolve_right fun H => h H.2⟩
  have hN : 0 < 1 - -(b * a⁻¹ * w) ∨ 1 - -(b * a⁻¹ * w) ≠ 0 ∧ ∃ k : ℤ, p = k :=
    hk.imp (fun h => e ▸ mul_pos h.2 (inv_pos.2 h.1)) (fun h => ⟨h0, h⟩)
  refine ⟨hN, ?_, ?_⟩
  · rcases hc with hn | hh | hn
    · exact .inl (by linarith [hN.resolve_right fun h => h.2.elim fun k e => hn k e])
    · exact .inl (by linarith [mul_nonneg hh hw.le])
    · by_cases hi : ∃ k : ℤ, p = k
      · obtain ⟨k, rfl⟩ := hi
        have hk : 0 ≤ k := by exact_mod_cast hn
        exact .inr ⟨k.toNat, by exact_mod_cast congrArg Neg.neg (Int.toNat_of_nonneg hk).symm⟩
      · exact .inl (by linarith [hN.resolve_right fun h => hi h.2])
  · have hh : 0 < a ∨ a ≠ 0 ∧ ∃ k : ℤ, p = k := hp.elim (fun h => .inr ⟨ha, h⟩) Or.inl
    have eqn : a * (1 - -(b * a⁻¹ * w)) = a + b * w := by rw [e]; field_simp
    exact eqn ▸ (RealRule.mul_rpow hh hN).2

private theorem exp_binomial_hypergeometric_real_derivative {p β ρ x : ℝ} {y z : ℝ → ℝ}
    (hβ : ¬IsNonpositiveInteger β) (hc : z x < 1 ∨ IsNonpositiveInteger (-p))
    (hy : HasDerivAt y (β * ρ * y x) x) (hz : HasDerivAt z (ρ * z x) x) :
    HasDerivAt (fun v => y v * realHypergeometric2F1 (-p) β (β + 1) (z v))
      (β * ρ * y x * (1 - z x) ^ p) x := by
  obtain ⟨f', df, he⟩ := realHypergeometric2F1_deriv hβ hc
  refine (hy.fun_mul (df.comp x hz)).congr_deriv ?_
  simp only [Function.comp, neg_neg] at he ⊢
  linear_combination ρ * y x * he

/-- The slopes need only keep the hypergeometric parameters and prefactor defined. -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain : CalculusRule := { rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate with
  id := "integration.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain"
  conditions := expBinomial2F1RealConditions false }

noncomputable def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads : List HeadSemantics := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads


theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate, expBinomial2F1RealConditions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = η, env "p" = p, env "F" = F, env "G" = G at *
  casesm* _ ∧ _
  have hG : 0 < G := by assumption
  have hF : 0 < F := by assumption
  have lF : Real.log F ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hF (by assumption)
  have a0 : a ≠ 0 := by assumption
  have d0 : d ≠ 0 := by assumption
  have e0 : e ≠ 0 := by assumption

  let S := (g * η * Real.log G)
  let ρ := Real.log F * (e * d)
  let β := S * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹))
  let Y (v : ℝ) := G ^ (η * (f + g * v))
  let W (v : ℝ) := F ^ (e * (c + d * v))
  let Z (v : ℝ) := -(b * a⁻¹ * W v)
  have hS : S ≠ 0 := by
    simp only [S, ne_eq, mul_eq_zero, not_or]; exact ⟨⟨by assumption, by assumption⟩, Real.log_ne_zero_of_pos_of_ne_one hG (by assumption)⟩
  have hβ : ¬IsNonpositiveInteger β := by
    have h : (∀ k : ℤ, β ≠ k) ∨ 0 < β := by
      have hh : (((0 < G) ∧ 0 < F ∧
          (((d ≠ 0 ∧ e ≠ 0) ∧ F ≠ 0 ∧ F ≠ 1 ∧ F ≠ -1) ∨
            (PowerExtension.realWithHeads E).powDefined (d * e * Real.log F) (-1))) ∧
          (∀ k : ℤ, β ≠ k)) ∨ ((0 < G) ∧ 0 < F ∧
          (((d ≠ 0 ∧ e ≠ 0) ∧ F ≠ 0 ∧ F ≠ 1 ∧ F ≠ -1) ∨
            (PowerExtension.realWithHeads E).powDefined (d * e * Real.log F) (-1))) ∧ 0 < β := by assumption
      exact hh.imp And.right And.right
    exact h.elim Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast not_isNonpositiveInteger_of_pos
  have hp : (∃ k : ℤ, p = k) ∨ 0 < a := by assumption
  have hcut : (∀ k : ℤ, p ≠ k) ∨ 0 ≤ b * a⁻¹ ∨ 0 ≤ p := by
    have hh : (∀ k : ℤ, p ≠ k) ∨ ((a ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) ∧ (0 < b * a⁻¹ ∨ b = 0 ∨ a = 0)) ∨ (0 < p ∨ p = 0) := by assumption
    refine hh.imp_right (Or.imp (fun h => ?_) fun h => h.elim le_of_lt (fun e => e.ge))
    exact h.2.elim le_of_lt (fun h => by rcases h with rfl | h; simp; exact (a0 h).elim)
  have hDom : ∀ᶠ v in 𝓝 t,
      (0 < 1 - Z v ∨ 1 - Z v ≠ 0 ∧ ∃ k : ℤ, p = k) ∧
      (Z v < 1 ∨ IsNonpositiveInteger (-p)) ∧
      (a + b * W v) ^ p = a ^ p * (1 - Z v) ^ p := by
    exact (show ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (a + b * W v) p from by assumption).mono
      fun v hv => exp_binomial_hypergeometric_real_domain a0 (Real.rpow_pos_of_pos hF _) hp hcut hv
  have hHead : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain (· < 1) (-p) β (β + 1) (Z v) :=
    hDom.mono fun _ h => .inl ⟨rfl, hβ, h.2.1⟩
  have hI : ∀ᶠ v in 𝓝 t, 0 < F ^ (e * (c + d * v)) := .of_forall fun _ => Real.rpow_pos_of_pos hF _
  have haP : (PowerExtension.realWithHeads E).powDefined a p := hp.elim (fun h => .inr ⟨a0, h⟩) Or.inl
  have hprod : β * ρ = S := by dsimp [β, ρ]; field_simp
  have dF : HasDerivAt W (ρ * W t) t :=
    (hasDerivAt_const_add_mul_real.const_mul e).const_rpow hF
  have dG : HasDerivAt (fun v => G ^ (η * (f + g * v))) (Real.log G * (η * g) * G ^ (η * (f + g * t))) t :=
    (hasDerivAt_const_add_mul_real.const_mul η).const_rpow hG
  have dY : HasDerivAt Y (β * ρ * Y t) t := by
    rw [hprod]
    refine (dG).congr_deriv ?_
    dsimp [Y, S]
    ring
  have dZ : HasDerivAt Z (ρ * Z t) t := by
    have h := dF.const_mul (-(b * a⁻¹))
    convert h using 1 <;> simp [Z, mul_assoc, mul_left_comm, mul_comm]
  have hD := exp_binomial_hypergeometric_real_derivative hβ hDom.self_of_nhds.2.1 dY dZ

  refine ⟨?_, ?_⟩
  · hyp_dom (hI.and hHead)
  · refine ((hD.const_mul (a ^ p * S⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hprod, hDom.self_of_nhds.2.2]
      dsimp [Y]
      field_simp
    · filter_upwards [hDom] with v h
      dsimp [Y, β, Z, W, S] at *
      ring

/-- The slopes need only keep the hypergeometric parameters and prefactor defined. -/
def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain : CalculusRule := { rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate with
  id := "integration.rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain"
  conditions := expBinomial2F1RealConditions true }

noncomputable def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads : List HeadSemantics := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate.heads


theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate.heads, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate, expBinomial2F1RealConditions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = η, env "r" = r, env "s" = s, env "t" = θ, env "p" = p, env "F" = F, env "G" = G,
      env "H" = H at *
  casesm* _ ∧ _
  have hG : 0 < G := by assumption
  have hH : 0 < H := by assumption
  have hF : 0 < F := by assumption
  have lF : Real.log F ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hF (by assumption)
  have a0 : a ≠ 0 := by assumption
  have d0 : d ≠ 0 := by assumption
  have e0 : e ≠ 0 := by assumption

  let S := (g * η * Real.log G + s * θ * Real.log H)
  let ρ := Real.log F * (e * d)
  let β := S * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹))
  let Y (v : ℝ) := G ^ (η * (f + g * v)) * H ^ (θ * (r + s * v))
  let W (v : ℝ) := F ^ (e * (c + d * v))
  let Z (v : ℝ) := -(b * a⁻¹ * W v)
  have hS : S ≠ 0 := by
    exact (show (g * η * Real.log G + s * θ * Real.log H) ≠ 0 from by assumption)
  have hβ : ¬IsNonpositiveInteger β := by
    have h : (∀ k : ℤ, β ≠ k) ∨ 0 < β := by
      have hh : (((0 < G ∧ 0 < H) ∧ 0 < F ∧
          (((d ≠ 0 ∧ e ≠ 0) ∧ F ≠ 0 ∧ F ≠ 1 ∧ F ≠ -1) ∨
            (PowerExtension.realWithHeads E).powDefined (d * e * Real.log F) (-1))) ∧
          (∀ k : ℤ, β ≠ k)) ∨ ((0 < G ∧ 0 < H) ∧ 0 < F ∧
          (((d ≠ 0 ∧ e ≠ 0) ∧ F ≠ 0 ∧ F ≠ 1 ∧ F ≠ -1) ∨
            (PowerExtension.realWithHeads E).powDefined (d * e * Real.log F) (-1))) ∧ 0 < β := by assumption
      exact hh.imp And.right And.right
    exact h.elim Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast not_isNonpositiveInteger_of_pos
  have hp : (∃ k : ℤ, p = k) ∨ 0 < a := by assumption
  have hcut : (∀ k : ℤ, p ≠ k) ∨ 0 ≤ b * a⁻¹ ∨ 0 ≤ p := by
    have hh : (∀ k : ℤ, p ≠ k) ∨ ((a ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) ∧ (0 < b * a⁻¹ ∨ b = 0 ∨ a = 0)) ∨ (0 < p ∨ p = 0) := by assumption
    refine hh.imp_right (Or.imp (fun h => ?_) fun h => h.elim le_of_lt (fun e => e.ge))
    exact h.2.elim le_of_lt (fun h => by rcases h with rfl | h; simp; exact (a0 h).elim)
  have hDom : ∀ᶠ v in 𝓝 t,
      (0 < 1 - Z v ∨ 1 - Z v ≠ 0 ∧ ∃ k : ℤ, p = k) ∧
      (Z v < 1 ∨ IsNonpositiveInteger (-p)) ∧
      (a + b * W v) ^ p = a ^ p * (1 - Z v) ^ p := by
    exact (show ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (a + b * W v) p from by assumption).mono
      fun v hv => exp_binomial_hypergeometric_real_domain a0 (Real.rpow_pos_of_pos hF _) hp hcut hv
  have hHead : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain (· < 1) (-p) β (β + 1) (Z v) :=
    hDom.mono fun _ h => .inl ⟨rfl, hβ, h.2.1⟩
  have hI : ∀ᶠ v in 𝓝 t, 0 < F ^ (e * (c + d * v)) := .of_forall fun _ => Real.rpow_pos_of_pos hF _
  have haP : (PowerExtension.realWithHeads E).powDefined a p := hp.elim (fun h => .inr ⟨a0, h⟩) Or.inl
  have hprod : β * ρ = S := by dsimp [β, ρ]; field_simp
  have dF : HasDerivAt W (ρ * W t) t :=
    (hasDerivAt_const_add_mul_real.const_mul e).const_rpow hF
  have dG : HasDerivAt (fun v => G ^ (η * (f + g * v))) (Real.log G * (η * g) * G ^ (η * (f + g * t))) t :=
    (hasDerivAt_const_add_mul_real.const_mul η).const_rpow hG
  have dH : HasDerivAt (fun v => H ^ (θ * (r + s * v))) (Real.log H * (θ * s) * H ^ (θ * (r + s * t))) t :=
    (hasDerivAt_const_add_mul_real.const_mul θ).const_rpow hH
  have dY : HasDerivAt Y (β * ρ * Y t) t := by
    rw [hprod]
    refine ((dG.fun_mul dH)).congr_deriv ?_
    dsimp [Y, S]
    ring
  have dZ : HasDerivAt Z (ρ * Z t) t := by
    have h := dF.const_mul (-(b * a⁻¹))
    convert h using 1 <;> simp [Z, mul_assoc, mul_left_comm, mul_comm]
  have hD := exp_binomial_hypergeometric_real_derivative hβ hDom.self_of_nhds.2.1 dY dZ

  refine ⟨?_, ?_⟩
  · hyp_dom (hI.and hHead)
  · refine ((hD.const_mul (a ^ p * S⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hprod, hDom.self_of_nhds.2.2]
      dsimp [Y]
      field_simp
    · filter_upwards [hDom] with v h
      dsimp [Y, β, Z, W, S] at *
      ring

/-- The slopes need only keep the hypergeometric parameters and prefactor defined. -/
def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain : CalculusRule := { rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate with
  id := "integration.rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain"
  conditions := expBinomial2F1RealConditions true }

noncomputable def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads : List HeadSemantics := rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate.heads


theorem rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain.heads, rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate.heads, rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormWithRealHypergeometricDomain, rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate, expBinomial2F1RealConditions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = η, env "r" = r, env "s" = s, env "t" = θ, env "p" = p, env "F" = F, env "G" = G,
      env "H" = H at *
  casesm* _ ∧ _
  have hG : 0 < G := by assumption
  have hH : 0 < H := by assumption
  have hF : 0 < F := by assumption
  have lF : Real.log F ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hF (by assumption)
  have a0 : a ≠ 0 := by assumption
  have d0 : d ≠ 0 := by assumption
  have e0 : e ≠ 0 := by assumption

  let S := (g * η * Real.log G + s * θ * Real.log H)
  let ρ := Real.log F * (e * d)
  let β := S * ((Real.log F)⁻¹ * (e⁻¹ * d⁻¹))
  let Y (v : ℝ) := G ^ (η * (f + g * v)) * H ^ (θ * (r + s * v))
  let W (v : ℝ) := F ^ (e * (c + d * v))
  let Z (v : ℝ) := -(b * a⁻¹ * W v)
  have hS : S ≠ 0 := by
    exact (show (g * η * Real.log G + s * θ * Real.log H) ≠ 0 from by assumption)
  have hβ : ¬IsNonpositiveInteger β := by
    have h : (∀ k : ℤ, β ≠ k) ∨ 0 < β := by
      have hh : (((0 < G ∧ 0 < H) ∧ 0 < F ∧
          (((d ≠ 0 ∧ e ≠ 0) ∧ F ≠ 0 ∧ F ≠ 1 ∧ F ≠ -1) ∨
            (PowerExtension.realWithHeads E).powDefined (d * e * Real.log F) (-1))) ∧
          (∀ k : ℤ, β ≠ k)) ∨ ((0 < G ∧ 0 < H) ∧ 0 < F ∧
          (((d ≠ 0 ∧ e ≠ 0) ∧ F ≠ 0 ∧ F ≠ 1 ∧ F ≠ -1) ∨
            (PowerExtension.realWithHeads E).powDefined (d * e * Real.log F) (-1))) ∧ 0 < β := by assumption
      exact hh.imp And.right And.right
    exact h.elim Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast not_isNonpositiveInteger_of_pos
  have hp : (∃ k : ℤ, p = k) ∨ 0 < a := by assumption
  have hcut : (∀ k : ℤ, p ≠ k) ∨ 0 ≤ b * a⁻¹ ∨ 0 ≤ p := by
    have hh : (∀ k : ℤ, p ≠ k) ∨ ((a ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) ∧ (0 < b * a⁻¹ ∨ b = 0 ∨ a = 0)) ∨ (0 < p ∨ p = 0) := by assumption
    refine hh.imp_right (Or.imp (fun h => ?_) fun h => h.elim le_of_lt (fun e => e.ge))
    exact h.2.elim le_of_lt (fun h => by rcases h with rfl | h; simp; exact (a0 h).elim)
  have hDom : ∀ᶠ v in 𝓝 t,
      (0 < 1 - Z v ∨ 1 - Z v ≠ 0 ∧ ∃ k : ℤ, p = k) ∧
      (Z v < 1 ∨ IsNonpositiveInteger (-p)) ∧
      (a + b * W v) ^ p = a ^ p * (1 - Z v) ^ p := by
    exact (show ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (a + b * W v) p from by assumption).mono
      fun v hv => exp_binomial_hypergeometric_real_domain a0 (Real.rpow_pos_of_pos hF _) hp hcut hv
  have hHead : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain (· < 1) (-p) β (β + 1) (Z v) :=
    hDom.mono fun _ h => .inl ⟨rfl, hβ, h.2.1⟩
  have hI : ∀ᶠ v in 𝓝 t, 0 < F ^ (e * (c + d * v)) := .of_forall fun _ => Real.rpow_pos_of_pos hF _
  have haP : (PowerExtension.realWithHeads E).powDefined a p := hp.elim (fun h => .inr ⟨a0, h⟩) Or.inl
  have hprod : β * ρ = S := by dsimp [β, ρ]; field_simp
  have dF : HasDerivAt W (ρ * W t) t :=
    (hasDerivAt_const_add_mul_real.const_mul e).const_rpow hF
  have dG : HasDerivAt (fun v => G ^ (η * (f + g * v))) (Real.log G * (η * g) * G ^ (η * (f + g * t))) t :=
    (hasDerivAt_const_add_mul_real.const_mul η).const_rpow hG
  have dH : HasDerivAt (fun v => H ^ (θ * (r + s * v))) (Real.log H * (θ * s) * H ^ (θ * (r + s * t))) t :=
    (hasDerivAt_const_add_mul_real.const_mul θ).const_rpow hH
  have dY : HasDerivAt Y (β * ρ * Y t) t := by
    rw [hprod]
    refine ((dG.fun_mul dH)).congr_deriv ?_
    dsimp [Y, S]
    ring
  have dZ : HasDerivAt Z (ρ * Z t) t := by
    have h := dF.const_mul (-(b * a⁻¹))
    convert h using 1 <;> simp [Z, mul_assoc, mul_left_comm, mul_comm]
  have hD := exp_binomial_hypergeometric_real_derivative hβ hDom.self_of_nhds.2.1 dY dZ
  have hNormalized : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined ((a + b * W v) * a⁻¹) p :=
    hDom.mono fun v h => by
      have eqn : (a + b * W v) * a⁻¹ = 1 - Z v := by dsimp [Z]; field_simp; ring
      rw [eqn]
      exact h.1
  have hInv : ∀ᶠ v in 𝓝 t, S ≠ 0 ∧ ((a + b * W v) * a⁻¹) ^ p ≠ 0 :=
    hNormalized.mono fun _ h => ⟨hS, (PowerAlgebraLaws.real_with_heads E).ne_zero _ _ h⟩
  refine ⟨?_, ?_⟩
  · hyp_dom (hI.and (hHead.and (hNormalized.and hInv)))
  · refine ((hD.const_mul (a ^ p * S⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hprod, hDom.self_of_nhds.2.2]
      dsimp [Y]
      field_simp
    · filter_upwards [hDom] with v h
      dsimp [Y, β, Z, W, S] at *
      have eqn : (a + b * F ^ (e * (c + d * v))) * a⁻¹ = 1 - -(b * a⁻¹ * F ^ (e * (c + d * v))) := by
        field_simp; ring
      rw [h.2.2, eqn]
      have h0 : (1 - -(b * a⁻¹ * F ^ (e * (c + d * v)))) ^ p ≠ 0 :=
        (PowerAlgebraLaws.real_with_heads E).ne_zero _ _ h.1
      generalize (1 - -(b * a⁻¹ * F ^ (e * (c + d * v)))) ^ p = N at *
      generalize (g * η * Real.log G + s * θ * Real.log H) = S₀ at *
      field_simp

end OSR.Rubi
