module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules001To018OfExpOfArctanAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: powers of `c + a² c x²` times `exp(n arctan(a x))` or `exp(n arccot(a x))` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.body rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") (env "n") (env "a") (hasDerivAt_arctan_mul_eq_div_quadratic A hd hA u0) hr u0).const_mul (env "a" * env "c" * (env "n" ^ 2 + 1))⁻¹
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.conditions rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.body rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.result rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") (env "n") (-1 * 2 * env "a" * (env "p" + 1)) (hasDerivAt_arctan_mul_eq_div_quadratic A hd hA u0) hp).const_mul (env "a" * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹
  refine ⟨_, fun _ => 2 * (env "p" + 1) * (2 * env "p" + 3) * (env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.heads rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.heads], fun E _ => rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.heads rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.body rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctan_mul_eq_div_quadratic A hd hA u0) hr u0).const_mul (-1 * (env "d" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads]) (fun E _ => branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "a" (branchCutsAreThin_of_moves (by decide))
      fun env h0 _ v hv e he => by
        obtain rfl := List.mem_singleton.1 he
        refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv), ?_⟩
        rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        read_rule
        rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
        simp)
    fun E _ => rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.conditions rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.body rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.result rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "p" + 1 ≠ 0 := by exact fun h => hc.2.1 (by linear_combination h)
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") 1 0 (hasDerivAt_arctan_mul_eq_div_quadratic A hd hA u0) hp).const_mul (2 * env "d" * (env "p" + 1))⁻¹
  refine ⟨_, fun _ => -1 * env "a" * env "c" * env "n" * (2 * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    beta_reduce
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads], fun E _ => rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads]) (fun E _ => branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "a" (branchCutsAreThin_of_moves (by decide))
      fun env h0 _ v hv e he => by
        obtain rfl := List.mem_singleton.1 he
        refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv), ?_⟩
        rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        read_rule
        rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
        simp)
    fun E _ => rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.conditions rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.body rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have n0 : env "n" ≠ 0 := by tauto
  have hq : 2 * (env "p" + 1) = env "n" ^ 2 := by linear_combination -hc.2.1
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctan_mul_eq_div_quadratic A hd hA u0) hp).const_mul (-1 * (env "a" * env "d" * env "n" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨⟨hp1 _ hv.1, hv.2⟩, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [hq]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.heads rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.heads], fun E _ => rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.heads rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.conditions rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.body rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.result rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") (env "n") (-1 * 2 * (env "p" + 1) * env "a") (hasDerivAt_arctan_mul_eq_div_quadratic A hd hA u0) hp).const_mul (-1 * (env "a" * env "d" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹)
  refine ⟨_, fun _ => (env "n" ^ 2 + -1 * 2 * (env "p" + 1)) * (env "d" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads], fun E _ => rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.body rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") (env "n") (-1 * env "a") (hasDerivAt_arccot_mul_eq_div_quadratic A hd w0 hA u0) hr u0).const_mul (-1 * (env "a" * env "c" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.conditions rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.body rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.result rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") (env "n") (2 * env "a" * (env "p" + 1)) (hasDerivAt_arccot_mul_eq_div_quadratic A hd w0 hA u0) hp).const_mul (-1 * (env "a" * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹)
  refine ⟨_, fun _ => 2 * (env "p" + 1) * (2 * env "p" + 3) * (env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.heads rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.heads], fun E _ => rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.heads rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.body rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") 1 (env "a" * env "n") (hasDerivAt_arccot_mul_eq_div_quadratic A hd w0 hA u0) hr u0).const_mul (-1 * (env "a" ^ 2 * env "c" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.conditions rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.body rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.result rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") (2 * (env "p" + 1)) (-1 * env "a" * env "n") (hasDerivAt_arccot_mul_eq_div_quadratic A hd w0 hA u0) hp).const_mul (env "a" ^ 2 * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹
  refine ⟨_, fun _ => env "n" * (2 * env "p" + 3) * (env "a" * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads], fun E _ => rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.conditions rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.body rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.result rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") (env "n") (2 * (env "p" + 1) * env "a") (hasDerivAt_arccot_mul_eq_div_quadratic A hd w0 hA u0) hp).const_mul (env "a" ^ 3 * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹
  refine ⟨_, fun _ => (env "n" ^ 2 + -1 * 2 * (env "p" + 1)) * (env "a" ^ 2 * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads], fun E _ => rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
