module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.2.2.3 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion` with a change: the condition c d + e √(-a c) ≠ 0; the test c ≥ 0 is not needed.
Without it: the result divides by c d + e √(-a c), so it has no value where that is 0, although the
integrand has one. -/
def rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
  id := rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "Nondegenerate"
  conditions := [.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0), 
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int 0)]}

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.conditions rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.body rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate, rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have h1 := mul_ne_zero_iff.1 H4
  have hr := (L.root_of_pos _ H1).1
  refine ⟨by tauto, by tauto, ?_⟩
  obtain ⟨h2, h3⟩ := h1
  have h5 := H2.2
  generalize I.root (a + c * x ^ 4) 2 = R at *
  generalize I.root (-1 * a * c) 2 = Q at *
  field_simp
  ring

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion` with a change: the condition b² - 4 a c > 0; the tests on q and on c d² - b d e + a e²
are not needed. Without it: over ℝ the result contains √(b² - 4 a c), which has no value for b² < 4
a c. -/
def rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule := {rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion with
  id := rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), 
    .ne (.var "c") (.int 0)]}

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  obtain ⟨H1, H2⟩ := hc
  have hr := (L.root_of_pos _ H1).1
  have hr0 := L.root_ne_zero hr (L.root_of_pos _ H1).2
  have hs := L.root_sq _ hr
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = Q at *
  obtain ⟨H3, H5⟩ := hF
  have hprod : (b + -1 * Q + 2 * c * x ^ 2) * (b + Q + 2 * c * x ^ 2) =
      4 * c * (a + b * x ^ 2 + c * x ^ 4) := by linear_combination -hs
  have h4 : (4 : 𝕜) ≠ 0 := by norm_num
  have h12 := mul_ne_zero (mul_ne_zero h4 H2) H5
  rw [← hprod] at h12
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (d + e * x ^ 2) q = W
  have k1 : (a + b * x ^ 2 + c * x ^ 4)⁻¹ =
      4 * c * ((b + -1 * Q + 2 * c * x ^ 2)⁻¹ * (b + Q + 2 * c * x ^ 2)⁻¹) := by
    have h4 : 4 * c ≠ 0 := mul_ne_zero h4 H2
    rw [← mul_inv, hprod, mul_inv, mul_inv_cancel_left₀ h4]
  have k2 : ∀ u w : 𝕜, u ≠ 0 → w ≠ 0 → u⁻¹ - w⁻¹ = (w - u) * (u⁻¹ * w⁻¹) := fun u w hu hw => by
    field_simp
  have k3 := k2 _ _ h1 h2
  have k4 := mul_inv_cancel₀ hr0
  rw [k1]
  generalize (b + -1 * Q + 2 * c * x ^ 2)⁻¹ = X at *
  generalize (b + Q + 2 * c * x ^ 2)⁻¹ = Y at *
  linear_combination 2 * c * W * Q⁻¹ * k3 + 4 * c * W * (X * Y) * k4

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting` with a change: the points with d = e x² are left out (`excluded`: d - e x²). Without
it: the integrand has a finite value at the zeros of d - e x², but the result or a new integrand
divides by 0 there. -/
def rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
  id := rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.var "q"), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "a") (.int 0), .ne (.var "c") (.int 0)]
  excluded := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))]}

/-- The heads `rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate` uses, with their registered meanings. -/
def rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body)
      rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.result rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hx1 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : -d + e * x ^ 2 ≠ 0 := fun h => H5 (by linear_combination -1 * h)
  have hn3 : d ^ 2 + -1 * e ^ 2 * x ^ 4 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 4 = (-1) * (-d + e * x ^ 2) * (d + e * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H6))
  have hk : d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ = 1 / (d + e * x ^ 2) := by
    rw [eq_div_iff hx1]
    linear_combination mul_inv_cancel₀ hn3
  have hn1 : d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ ≠ 0 := by
    rw [hk]
    exact div_ne_zero (one_ne_zero) ((L.pow.ne_zero _ _ H6))
  have hp2 := L.pow_eq_of_zpow_eq (v := d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (d + e * x ^ 2) ^ k1) (-k1) (hn1)
      (by push_cast; ring) (by
      rw [hk, one_div, ← zpow_neg_one, ← zpow_mul (d + e * x ^ 2), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H7, ⟨hn3, hn3⟩, hp2.1⟩, ?_⟩
  ring

theorem rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.conditions rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have hd : env "d" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting])
  have he : env "e" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting])
  have h1 : HasDerivAt (fun v => env "d" + -1 * env "e" * v ^ 2) (-1 * env "e" * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).const_add (env "d")).congr_deriv ?_
    push_cast
    ring
  refine (eventually_ne_zero_of_hasDerivAt h1 fun h => ?_).mono fun v hv => ?_
  · have ht : t ≠ 0 := by
      rintro rfl
      exact hd (by linear_combination h)
    exact mul_ne_zero (mul_ne_zero (by norm_num) he) (mul_ne_zero two_ne_zero ht)
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue] using hv⟩

theorem rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.heads rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.heads], fun E _ => ⟨rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E),
    ((rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.heads rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.heads], fun E _ => ⟨rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
    ((rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
