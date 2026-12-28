module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section
noncomputable section

/-! # Separating the two varying roots without restricting the affine order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The root quotient is locally constant independently of the unchanged affine order. -/
def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder : CalculusRule := { rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:77"
  conditions := [.ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.var "x"))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.conditions F' rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.result rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder] at hc hF hz ⊢
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have dx0 : P.powDefined x (2)⁻¹ := by grind
  have x0 := L.pow.ne_zero _ _ dx0
  have rx := L.root_of_half _ _ 1 dx0 (by norm_num)
  have a0 : PowerEquals P x (2)⁻¹ (I.root x 2) := ⟨dx0, L.pow_half _ x0⟩
  have na0 := a0.ne_zero L
  have dv00 : P.powDefined ((b + (c * x))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((b + (c * x))) ((2)⁻¹) (I.root ((b + (c * x))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    all_goals try generalize I.root x 2 = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((b * x) + (c * (x) ^ 2))) 2 := by grind
  have u0n : ((b * x) + (c * (x) ^ 2)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P (((b * x) + (c * (x) ^ 2))) ((2)⁻¹) (I.root (((b * x) + (c * (x) ^ 2))) 2)
      := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try generalize I.root x 2 = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root x 2 = y0 at *
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root u0b 2 = yv1 at *
    try obtain rfl := sq0
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.body rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder] at hc'
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc'
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder] at hv ⊢
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
          slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
          try ring⟩
  · exact ⟨hF.mono fun v hv => by
      simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder] at hv ⊢
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
          slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
          try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.heads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.heads]) rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]))

/-- The root quotient is locally constant independently of the unchanged affine order. -/
def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder : CalculusRule := { rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:88"
  conditions := [.ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder.heads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder .complex :=
  rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingAtAnyAffineOrder_holds_complex

end OSR.Rubi
