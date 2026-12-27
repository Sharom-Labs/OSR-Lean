module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.2: powers of `x` times powers of `a + b arctan (c x^n)`, by parts
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction_result_hasDerivAt_integrand (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (env : String → 𝕜) (hc : AllConditionsHold I P env rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.conditions) (t : 𝕜)
    (ht : TermIsDefined I P (Function.update env "x" t) rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.result) ∧
      ∀ i ∈ rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.body := by
  simp only [rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨⟨hx, hA⟩, hP⟩⟩ := ht
  have m0 := hc.1
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  have h3 : P.powDefined t (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have h4 : P.pow t (env "m" + 1) = P.pow t (env "m") * t := by simpa using L.pow.pow_add_int t (env "m") 1 t0
  have h5 := L.alg.add _ _ _ hm hx
  have h6 : HasDerivAt (fun v => P.pow v (env "m" + 1)) ((env "m" + 1) * P.pow t (env "m")) t :=
    (L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr h3)).congr_deriv (by simp)
  obtain ⟨g1, g2, g3⟩ := L.hasDerivAt_linear_arctan_monomial_pow A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx hA hP
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring, (h6.fun_mul g3).mul_const (env "m" + 1)⁻¹,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  rw [h4, h5.2]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

theorem rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction_result_hasDerivAt_integrand (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (env : String → 𝕜) (hc : AllConditionsHold I P env rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.conditions) (t : 𝕜)
    (ht : TermIsDefined I P (Function.update env "x" t) rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.result) ∧
      ∀ i ∈ rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.body := by
  simp only [rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨⟨⟨hx, w0⟩, hA⟩, hP⟩⟩ := ht
  have m0 := hc.1
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  have h3 : P.powDefined t (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have h4 : P.pow t (env "m" + 1) = P.pow t (env "m") * t := by simpa using L.pow.pow_add_int t (env "m") 1 t0
  have h5 := L.alg.add _ _ _ hm hx
  have h6 : HasDerivAt (fun v => P.pow v (env "m" + 1)) ((env "m" + 1) * P.pow t (env "m")) t :=
    (L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr h3)).congr_deriv (by simp)
  obtain ⟨g1, g2, g3⟩ := L.hasDerivAt_linear_arccot_monomial_pow A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx w0 hA hP
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring, (h6.fun_mul g3).mul_const (env "m" + 1)⁻¹,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  rw [h4, h5.2]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

theorem rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_of_laws (L : InterpretationLaws I P) : ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.conditions rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.body rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.result rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, ⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
  have h1 := L.alg.mul_int t (env "n") (-1) hx
  rw [show env "n" * ((-1 : ℤ) : 𝕜) = -1 * env "n" by push_cast; ring, zpow_neg_one] at h1
  have e : (P.pow t (env "n"))⁻¹ * (env "c")⁻¹ = (env "c" * P.pow t (env "n"))⁻¹ := by rw [mul_inv, mul_comm]
  have c0 := left_ne_zero_of_mul w0
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · rw [h1.2, e]
    tauto
  · rw [h1.2, e]
    ring

end

theorem rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.heads rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.heads], fun E _ => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.heads rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction.heads])
    (fun E _ => (branchCutsAreThin_arctan_monomial (fun env hc => by
      simp only [rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction] at hc
      read_rule at hc
      exact hc.2) fun env t ht => by
      simp only [rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction] at ht
      read_rule at ht
      exact ht.2.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.heads rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.heads], fun E _ => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.heads rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction.heads])
    (fun E _ => (branchCutsAreThin_arccot_monomial (fun env hc => by
      simp only [rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction] at hc
      read_rule at hc
      exact hc.2.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
      simp only [rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction] at ht
      read_rule at ht
      exact ht.2.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

/-- The heads `rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting` uses. -/
def rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads : List HeadSemantics := []

theorem rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads], fun E _ => rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads], fun E _ => rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
