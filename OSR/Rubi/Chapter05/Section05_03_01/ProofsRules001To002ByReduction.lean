module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules001To010
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.1: powers of `a + b arctan (c x^n)`, by parts
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction_result_hasDerivAt_integrand (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (env : String → 𝕜) (hc : AllConditionsHold I P env rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.conditions) (t : 𝕜)
    (ht : TermIsDefined I P (Function.update env "x" t) rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.result) ∧
      ∀ i ∈ rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.body := by
  simp only [rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hx, hA⟩, hP⟩ := ht
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  obtain ⟨g1, g2, g3⟩ := L.hasDerivAt_linear_arctan_monomial_pow A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx hA hP
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * env "p", _, fun v z => by ring, (hasDerivAt_id' t).fun_mul g3,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

theorem rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction_result_hasDerivAt_integrand (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) (env : String → 𝕜) (hc : AllConditionsHold I P env rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.conditions) (t : 𝕜)
    (ht : TermIsDefined I P (Function.update env "x" t) rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.result) ∧
      ∀ i ∈ rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.body := by
  simp only [rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  obtain ⟨g1, g2, g3⟩ := L.hasDerivAt_linear_arccot_monomial_pow A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx w0 hA hP
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * env "p", _, fun v z => by ring, (hasDerivAt_id' t).fun_mul g3,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

end

theorem rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.heads rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.heads], fun E _ => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.heads rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.heads])
    (fun E _ => (branchCutsAreThin_arctan_monomial (fun env hc => by
      simp only [rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction] at hc
      read_rule at hc
      exact hc) fun env t ht => by
      simp only [rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction] at ht
      read_rule at ht
      exact ht.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.heads rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.heads], fun E _ => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.heads rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.heads])
    (fun E _ => (branchCutsAreThin_arccot_monomial (fun env hc => by
      simp only [rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction] at hc
      read_rule at hc
      exact hc.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
      simp only [rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction] at ht
      read_rule at ht
      exact ht.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

end OSR.Rubi
