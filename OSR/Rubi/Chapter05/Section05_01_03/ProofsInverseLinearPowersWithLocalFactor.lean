module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.InverseLinearProductOrders
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseTrigLinearProductFactor
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

/-! # Rewrite inverse trigonometric integrands using a locally constant factor. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the phase of the two linear powers in their actual quotient, rather than
requiring it to be the principal power of the scale. -/
def rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor : CalculusRule :=
  let u := Expr.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let v := Expr.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))
  let z := Expr.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
  { rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting with
    id := "integration.rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.pow u (.var "q")) (.pow v (.var "q")))
      (.pow (.pow z (.var "q")) (.int (-1)))) (.var "I1")
    conditions := [
      .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
      .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
      inverseLinearProductOrders] }

private theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (H : ∀ u p q, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.conditions rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.body rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.result rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting, inverseLinearProductOrders] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨h1, h2, hord⟩ := hc
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have dU : P.powDefined (env "d" + env "e" * t) (env "p") := by tauto
  have dV : P.powDefined (env "f" + env "g" * t) (env "q") := by tauto
  have dUq := inverse_linear_order_defined L H dU hord
  have hDiff := L.pow_eq_of_two_exponent_integer_shift (e := env "p" + -1 * env "q")
    1 (-1) 0 dU dUq rfl (by push_cast; ring) rfl
  obtain ⟨hZq, hφ⟩ := arcsin_linear_product_factor L ic h1 h2 hf dUq dV
  have y := L.alg.ne_zero _ _ hZq
  refine ⟨fun _ => 0, fun v => P.pow (env "d" + env "e" * v) (env "q") * P.pow (env "f" + env "g" * v) (env "q") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "q"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    hφ.congr_of_eventuallyEq (.of_forall fun v => by ring), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hφ
     beta_reduce
     rw [hDiff.2]
     simp only [zpow_one, zpow_neg_one, zpow_zero, mul_one]
     generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "q") = y1 at *
     have hq0 := L.pow_ne dUq
     generalize P.pow (env "d" + env "e" * t) (env "q") = W at *
     field_simp
     ring)

/-- No additional heads are used. -/
def rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.heads : List HeadSemantics := []

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.heads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.heads], fun E _ => rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor_holds_of_laws
    (InterpretationLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
    (all_orders_of_noninteger_real E)⟩

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.heads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.heads], fun E _ => rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor_holds_of_laws
    (InterpretationLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)
    (all_orders_of_noninteger_complex E)⟩

/-- Both slopes may be zero; the nonzero constant linear factors still have powers. -/
theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor_instance :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "e" ∨ k = "g" ∨ k = "p" ∨ k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.conditions ∧
      TermIsDefined .real .real env rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor.body := by
  norm_num [rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactor, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting, inverseLinearProductOrders, AllConditionsHold,
    ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]
  exact Or.inl ⟨1, by norm_num⟩

/-- At integral `p`, remove the power of the first linear base instead. -/
def rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase : CalculusRule :=
  let u := Expr.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let v := Expr.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))
  let inverse := Expr.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") inverse)) (.var "n")
  let z := Expr.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
  { rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting with
    id := "integration.rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.pow u (.var "p")) (.pow v (.var "p")))
      (.pow (.pow z (.var "p")) (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow v (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))) (.pow z (.var "p"))) w)]
    conditions := [
      .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
      .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
      .int (.var "p")] }

private theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.conditions rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.body rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.result rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨h1, h2, ⟨k, hk⟩⟩ := hc
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have dU : P.powDefined (env "d" + env "e" * t) (env "p") := by tauto
  have dV : P.powDefined (env "f" + env "g" * t) (env "q") := by tauto
  have d0 : env "d" ≠ 0 := fun h => (L.pow.ne_zero _ _ dU) (by
    have e0 : env "e" = 0 := by simpa [h] using h2
    rw [h, e0]
    ring)
  have h1' : env "g" * env "d" + env "f" * env "e" = 0 := by linear_combination h1
  have h2' : env "g" ^ 2 = env "c" ^ 2 * env "f" ^ 2 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.1 (?_ : env "d" ^ 2 * _ = 0)).resolve_left (pow_ne_zero _ d0)
    linear_combination env "f" ^ 2 * h2 + (env "d" * env "g" - env "e" * env "f") * h1
  have dVp : P.powDefined (env "f" + env "g" * t) (env "p") :=
    hk.symm ▸ L.pow.int_defined _ k (L.pow.ne_zero _ _ dV)
  have hDiff := L.pow_eq_of_two_exponent_integer_shift (e := env "q" + -1 * env "p")
    1 (-1) 0 dV dVp rfl (by push_cast; ring) rfl
  obtain ⟨hZp, hφ⟩ := arcsin_linear_product_factor L ic h1' h2' hf dVp dU
  have y := L.alg.ne_zero _ _ hZp
  refine ⟨fun _ => 0, fun v => P.pow (env "d" + env "e" * v) (env "p") * P.pow (env "f" + env "g" * v) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    hφ.congr_of_eventuallyEq (.of_forall fun v => by ring), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hφ
     beta_reduce
     rw [hDiff.2]
     simp only [zpow_one, zpow_neg_one, zpow_zero, mul_one]
     generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = Z at *
     have hp0 := L.pow_ne dVp
     generalize P.pow (env "f" + env "g" * t) (env "p") = W at *
     field_simp
     ring)


/-- No additional heads are used. -/
def rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.heads : List HeadSemantics := []

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.heads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.heads], fun E _ => rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase_holds_of_laws
    (InterpretationLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.heads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.heads], fun E _ => rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase_holds_of_laws
    (InterpretationLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)⟩

/-- When `p = 0` and `q = 1/2`, the first base can be negative. -/
theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase_instance :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "e" ∨ k = "g" ∨ k = "p" ∨ k = "b" then 0
      else if k = "q" then 1 / 2 else if k = "d" then -1 else 1
    AllConditionsHold .real .real env rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.conditions ∧
      TermIsDefined .real .real env rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase.body := by
  norm_num [rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingLocalFactorOnSecondBase, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]
  exact ⟨0, by norm_num⟩

/-- Keep the phase of the two linear powers in their actual quotient, rather than
requiring it to be the principal power of the scale. -/
def rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor : CalculusRule :=
  let u := Expr.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let v := Expr.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))
  let z := Expr.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
  { rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting with
    id := "integration.rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.pow u (.var "q")) (.pow v (.var "q")))
      (.pow (.pow z (.var "q")) (.int (-1)))) (.var "I1")
    conditions := [
      .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
      .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
      inverseLinearProductOrders] }

private theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (H : ∀ u p q, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.conditions rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.body rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.result rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting, inverseLinearProductOrders] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨h1, h2, hord⟩ := hc
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have dU : P.powDefined (env "d" + env "e" * t) (env "p") := by tauto
  have dV : P.powDefined (env "f" + env "g" * t) (env "q") := by tauto
  have dUq := inverse_linear_order_defined L H dU hord
  have hDiff := L.pow_eq_of_two_exponent_integer_shift (e := env "p" + -1 * env "q")
    1 (-1) 0 dU dUq rfl (by push_cast; ring) rfl
  obtain ⟨hZq, hφ⟩ := arcsin_linear_product_factor L ic h1 h2 ((ic.arccos_iff _).1 hf) dUq dV
  have y := L.alg.ne_zero _ _ hZq
  refine ⟨fun _ => 0, fun v => P.pow (env "d" + env "e" * v) (env "q") * P.pow (env "f" + env "g" * v) (env "q") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "q"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    hφ.congr_of_eventuallyEq (.of_forall fun v => by ring), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hφ
     beta_reduce
     rw [hDiff.2]
     simp only [zpow_one, zpow_neg_one, zpow_zero, mul_one]
     generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "q") = y1 at *
     have hq0 := L.pow_ne dUq
     generalize P.pow (env "d" + env "e" * t) (env "q") = W at *
     field_simp
     ring)

/-- No additional heads are used. -/
def rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.heads : List HeadSemantics := []

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.heads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.heads], fun E _ => rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor_holds_of_laws
    (InterpretationLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
    (all_orders_of_noninteger_real E)⟩

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.heads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.heads], fun E _ => rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor_holds_of_laws
    (InterpretationLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)
    (all_orders_of_noninteger_complex E)⟩

/-- Both slopes may be zero; the nonzero constant linear factors still have powers. -/
theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor_instance :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "e" ∨ k = "g" ∨ k = "p" ∨ k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.conditions ∧
      TermIsDefined .real .real env rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor.body := by
  norm_num [rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactor, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting, inverseLinearProductOrders, AllConditionsHold,
    ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]
  exact Or.inl ⟨1, by norm_num⟩

/-- At integral `p`, remove the power of the first linear base instead. -/
def rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase : CalculusRule :=
  let u := Expr.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let v := Expr.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))
  let inverse := Expr.app1 .arccos (.app2 .mul (.var "c") (.var "x"))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") inverse)) (.var "n")
  let z := Expr.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
  { rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting with
    id := "integration.rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.pow u (.var "p")) (.pow v (.var "p")))
      (.pow (.pow z (.var "p")) (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow v (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))) (.pow z (.var "p"))) w)]
    conditions := [
      .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
      .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
      .int (.var "p")] }

private theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.conditions rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.body rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.result rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨h1, h2, ⟨k, hk⟩⟩ := hc
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have dU : P.powDefined (env "d" + env "e" * t) (env "p") := by tauto
  have dV : P.powDefined (env "f" + env "g" * t) (env "q") := by tauto
  have d0 : env "d" ≠ 0 := fun h => (L.pow.ne_zero _ _ dU) (by
    have e0 : env "e" = 0 := by simpa [h] using h2
    rw [h, e0]
    ring)
  have h1' : env "g" * env "d" + env "f" * env "e" = 0 := by linear_combination h1
  have h2' : env "g" ^ 2 = env "c" ^ 2 * env "f" ^ 2 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.1 (?_ : env "d" ^ 2 * _ = 0)).resolve_left (pow_ne_zero _ d0)
    linear_combination env "f" ^ 2 * h2 + (env "d" * env "g" - env "e" * env "f") * h1
  have dVp : P.powDefined (env "f" + env "g" * t) (env "p") :=
    hk.symm ▸ L.pow.int_defined _ k (L.pow.ne_zero _ _ dV)
  have hDiff := L.pow_eq_of_two_exponent_integer_shift (e := env "q" + -1 * env "p")
    1 (-1) 0 dV dVp rfl (by push_cast; ring) rfl
  obtain ⟨hZp, hφ⟩ := arcsin_linear_product_factor L ic h1' h2' ((ic.arccos_iff _).1 hf) dVp dU
  have y := L.alg.ne_zero _ _ hZp
  refine ⟨fun _ => 0, fun v => P.pow (env "d" + env "e" * v) (env "p") * P.pow (env "f" + env "g" * v) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    hφ.congr_of_eventuallyEq (.of_forall fun v => by ring), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hφ
     beta_reduce
     rw [hDiff.2]
     simp only [zpow_one, zpow_neg_one, zpow_zero, mul_one]
     generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = Z at *
     have hp0 := L.pow_ne dVp
     generalize P.pow (env "f" + env "g" * t) (env "p") = W at *
     field_simp
     ring)


/-- No additional heads are used. -/
def rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.heads : List HeadSemantics := []

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.heads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.heads], fun E _ => rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase_holds_of_laws
    (InterpretationLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.heads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.heads], fun E _ => rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase_holds_of_laws
    (InterpretationLaws.complexWithHeads E) (inverseFunctionDerivativeLaws_complexWithHeads E)⟩

/-- When `p = 0` and `q = 1/2`, the first base can be negative. -/
theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase_instance :
    let env : String → ℝ := fun k => if k = "c" ∨ k = "e" ∨ k = "g" ∨ k = "p" ∨ k = "b" then 0
      else if k = "q" then 1 / 2 else if k = "d" then -1 else 1
    AllConditionsHold .real .real env rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.conditions ∧
      TermIsDefined .real .real env rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase.body := by
  norm_num [rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingLocalFactorOnSecondBase, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
