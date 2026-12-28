module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Normalizing the affine base on its real power domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem normalized_real_power (d v u m k : ℝ) (h : u = d * v) (hd : d ≠ 0) (hu : u ≠ 0)
    (H : (0 < d ∧ 0 < u) ∨ ((∃ j : ℤ, m = j) ∧ (∃ j : ℤ, k = j))) :
    PowerExtension.real.powDefined v m ∧ PowerExtension.real.powDefined d k ∧
    PowerExtension.real.powDefined u (m + -(k)) ∧ PowerExtension.real.powDefined v (m + -(k)) ∧
    PowerExtension.real.pow v (m + -(k)) ≠ 0 ∧
    PowerExtension.real.pow d k * PowerExtension.real.pow u (m + -(k)) *
      (PowerExtension.real.pow v (m + -(k)))⁻¹ = PowerExtension.real.pow d m ∧
    PowerExtension.real.pow d m * PowerExtension.real.pow v m = PowerExtension.real.pow u m := by
  have hv : v ≠ 0 := by intro hv; exact hu (by simp [h, hv])
  rcases H with ⟨hdp, hup⟩ | ⟨⟨j, rfl⟩, ⟨l, rfl⟩⟩
  · have hvp := pos_of_mul_pos_right (h ▸ hup) hdp.le
    simp only [real_pow_defined_iff, real_pow_eq]
    refine ⟨.inl hvp, .inl hdp, .inl hup, .inl hvp, (Real.rpow_pos_of_pos hvp _).ne', ?_, ?_⟩
    · rw [h, Real.mul_rpow hdp.le hvp.le, mul_assoc, mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hvp _).ne', mul_one,
        ← Real.rpow_add hdp, add_comm k, neg_add_cancel_right]
    · rw [h, Real.mul_rpow hdp.le hvp.le]
  · have hq : (j : ℝ) + -(l : ℝ) = ((j - l : ℤ) : ℝ) := by push_cast; ring
    rw [hq]
    let K := PowerDerivativeLaws.real
    refine ⟨K.int_defined _ j hv, K.int_defined _ l hd, K.int_defined _ (j-l) hu, K.int_defined _ (j-l) hv,
      by simp only [K.pow_int]; exact zpow_ne_zero _ hv, ?_, ?_⟩
    · simp only [K.pow_int, h, mul_zpow]
      rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hv), mul_one, ← zpow_add₀ hd]
      congr 1 <;> omega
    · simp only [K.pow_int, h, mul_zpow]

private theorem normalized_real_at (d e m k x : ℝ) (hd : d ≠ 0)
    (hm : (∃ j : ℤ, m = j) ∨ 0 < d) (hk : (∃ j : ℤ, k = j) ∨ 0 < d)
    (hkM : (∃ j : ℤ, k = j) ∨ (¬∃ j : ℤ, m = j) ∨ e = 0)
    (hA : PowerExtension.real.powDefined (d + e * x) m) :
    PowerExtension.real.powDefined (1 + e * x * d⁻¹) m ∧ PowerExtension.real.powDefined d k ∧
    PowerExtension.real.powDefined (d + e * x) (m + -(k)) ∧ PowerExtension.real.powDefined (1 + e * x * d⁻¹) (m + -(k)) ∧
    PowerExtension.real.pow (1 + e * x * d⁻¹) (m + -(k)) ≠ 0 ∧
    PowerExtension.real.pow d k * PowerExtension.real.pow (d + e * x) (m + -(k)) *
      (PowerExtension.real.pow (1 + e * x * d⁻¹) (m + -(k)))⁻¹ = PowerExtension.real.pow d m ∧
    PowerExtension.real.pow d m * PowerExtension.real.pow (1 + e * x * d⁻¹) m = PowerExtension.real.pow (d + e * x) m := by
  have hu : d + e * x = d * (1 + e * x * d⁻¹) := by field_simp
  have hD := (real_pow_defined_iff _ _).1 hA
  refine normalized_real_power d _ _ m k hu (hd) (base_ne_zero_of_pow_defined hD) ?_
  by_cases hmI : ∃ j : ℤ, m = j
  · rcases hk with hkI | hdP
    · exact Or.inr ⟨hmI, hkI⟩
    · rcases hkM with hkI | hnI | he
      · exact Or.inr ⟨hmI, hkI⟩
      · exact (hnI hmI).elim
      · exact Or.inl ⟨hdP, by simpa [he] using hdP⟩
  · exact Or.inl ⟨hm.resolve_left hmI, hD.resolve_right (fun h => hmI h.2)⟩

/-- The written quotient has the single value `d^m` on every defined real component. -/
def rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization : CalculusRule := { rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:43"
  conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.or (.nint (.var "m")) (.eq (.var "e") (.int 0)))] }

noncomputable def rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization.heads rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_) (fun env hc x y hx hy => ?_)
  all_goals
    simp only [rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewritingWithRealNormalization, rubi01_02_01_02Rule043LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined,
      TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, Expr.args, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, neg_mul, one_mul, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      ] at *
  · obtain ⟨hk, hd, hm, hkD, hkM⟩ := hc
    obtain ⟨hA, hQ⟩ := hF
    obtain ⟨hv, hdk, huq, hvq, hvq0, hC, hV⟩ := normalized_real_at (env "d") (env "e") (env "m")
      ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "m"]) x hd hm
      (hkD.imp_left And.right) (hkM.imp_left And.right) hA
    refine ⟨by tauto, by tauto, ?_⟩
    erw [← mul_assoc, hC, ← mul_assoc, hV]
    rfl
  · obtain ⟨hk, hd, hm, hkD, hkM⟩ := hc
    have h t (hA : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * t) (env "m")) :=
      (normalized_real_at (env "d") (env "e") (env "m")
        ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "m"]) t hd hm
        (hkD.imp_left And.right) (hkM.imp_left And.right) hA).2.2.2.2.2.1
    exact (h x hx.1).trans (h y hy.1).symm

/-- The written quotient has the single value `d^m` on every defined real component. -/
def rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization : CalculusRule := { rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:52"
  conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.or (.nint (.var "m")) (.eq (.var "e") (.int 0)))] }

noncomputable def rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization.heads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_) (fun env hc x y hx hy => ?_)
  all_goals
    simp only [rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingWithRealNormalization, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined,
      TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, Expr.args, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, neg_mul, one_mul, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      ] at *
  · obtain ⟨hk, hd, hm, hkD, hkM⟩ := hc
    obtain ⟨hA, hQ⟩ := hF
    obtain ⟨hv, hdk, huq, hvq, hvq0, hC, hV⟩ := normalized_real_at (env "d") (env "e") (env "m")
      ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "m"]) x hd hm
      (hkD.imp_left And.right) (hkM.imp_left And.right) hA
    refine ⟨by tauto, by tauto, ?_⟩
    erw [← mul_assoc, hC, ← mul_assoc, hV]
    rfl
  · obtain ⟨hk, hd, hm, hkD, hkM⟩ := hc
    have h t (hA : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * t) (env "m")) :=
      (normalized_real_at (env "d") (env "e") (env "m")
        ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "m"]) t hd hm
        (hkD.imp_left And.right) (hkM.imp_left And.right) hA).2.2.2.2.2.1
    exact (h x hx.1).trans (h y hy.1).symm

/-- The written quotient has the single value `d^m` on every defined real component. -/
def rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization : CalculusRule := { rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:53"
  conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.or (.nint (.var "m")) (.eq (.var "e") (.int 0)))] }

noncomputable def rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization.heads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_) (fun env hc x y hx hy => ?_)
  all_goals
    simp only [rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingWithRealNormalization, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined,
      TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, Expr.args, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, neg_mul, one_mul, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      ] at *
  · obtain ⟨hk, hd, hm, hkD, hkM⟩ := hc
    obtain ⟨hA, hQ⟩ := hF
    obtain ⟨hv, hdk, huq, hvq, hvq0, hC, hV⟩ := normalized_real_at (env "d") (env "e") (env "m")
      ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "m"]) x hd hm
      (hkD.imp_left And.right) (hkM.imp_left And.right) hA
    refine ⟨by tauto, by tauto, ?_⟩
    erw [← mul_assoc, hC, ← mul_assoc, hV]
    rfl
  · obtain ⟨hk, hd, hm, hkD, hkM⟩ := hc
    have h t (hA : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * t) (env "m")) :=
      (normalized_real_at (env "d") (env "e") (env "m")
        ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "m"]) t hd hm
        (hkD.imp_left And.right) (hkM.imp_left And.right) hA).2.2.2.2.2.1
    exact (h x hx.1).trans (h y hy.1).symm

end OSR.Rubi
