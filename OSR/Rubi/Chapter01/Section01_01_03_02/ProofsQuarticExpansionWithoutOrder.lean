module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
public import OSR.Toolkit.QuarticOrderExpansion
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LinearCombinationRoots

/-! # Quartic partial fractions without order tests. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The quadratics still factor the source denominator when the order tests fail. -/
def rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder : CalculusRule := { rubi01_01_03_02Rule041XPowerOverBinomialExpansion with
  id := "integration.rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder"
  conditions := quarticIntegralCondition :: quarticExpansionScales }

/-- Over ℝ, no order restriction is needed if the source already requires `x > 0`. -/
def rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder : CalculusRule := { rubi01_01_03_02Rule041XPowerOverBinomialExpansion with
  id := "integration.rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder"
  conditions := quarticFullDomainConditions true }

def rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder.heads : List HeadSemantics := rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads

/-- On the complex slit plane the principal quarter power needs no exponent restriction. -/
def rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder : CalculusRule := { rubi01_01_03_02Rule041XPowerOverBinomialExpansion with
  id := "integration.rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder"
  conditions := quarticExpansionScales
  offCutComplex := [.var "x"] }

def rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder.heads : List HeadSemantics := rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads

def rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.heads : List HeadSemantics := rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem quartic_expansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (cs : List Condition) (body : Expr)
    (hBody : ∀ env t, AllConditionsHold I P env cs →
      TermIsDefined I P (Function.update env "x" t) body →
        AllConditionsHold I P env quarticExpansionScales ∧
        TermIsDefined I P (Function.update env "x" t) rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body ∧
        QuarticCoordinate P t (env "n"))
    (hValue : ∀ env, exprValue I P env body = exprValue I P env rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body) :
    ReductionHoldsForAllExponents I P "x" cs body rubi01_01_03_02Rule041XPowerOverBinomialExpansion.result rubi01_01_03_02Rule041XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hD => ?_
  obtain ⟨hc,hF,hQ⟩ := hBody env x hc hD
  rw [hValue]
  simp only [quarticExpansionScales,rubi01_01_03_02Rule041XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨⟨hb, hab⟩, hrt⟩, hs, hs0⟩ := hc
  have hab0 : a * b⁻¹ ≠ 0 := fun h =>
    hrt (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ hab, h]))
  obtain ⟨h0, h1, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.root_pow _ 4⁻¹ hab hab0
  have h4 := L.root_power_pow_eq_self h3 4 (by norm_num)
  obtain ⟨p1,p2,p4,hShift⟩ := hQ
  have h5 := L.rootDefined_ofNat 2
  have h6 := L.root_sq _ h5
  have h7 := L.pow_ne h3
  have hq := L.root_ne_zero h5 two_ne_zero
  have hy := L.pow_ne p1
  have h8 : a = b * P.pow (a * b⁻¹) 4⁻¹ ^ 4 := by rw [h4]; field_simp
  have p5 := hShift m h0
  rw [p4] at h2
  rw [p2.2, p4, p5.2]
  generalize I.ext.fn "s" [a, b] = s at *
  generalize P.pow (a * b⁻¹) 4⁻¹ = r at *
  generalize I.root 2 2 = q at *
  generalize P.pow x (n * 4⁻¹) = y at *
  have key : ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b = s ^ 4 * (a + b * y ^ 4) := by
    simpa only [sub_eq_add_neg, neg_mul, one_mul] using
      (quartic_order_product (s := s) (y := y) h6 h8)
  have h9 := left_ne_zero_of_mul (key ▸ mul_ne_zero (pow_ne_zero 4 hs0) h2)
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 h9
  have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq) hb) (mul_ne_zero hs0 h7)
  refine ⟨⟨⟨p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1⟩, hs, p2.1⟩, h10⟩,
    p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1⟩, hs, p2.1⟩, h11⟩,
    ⟨⟨hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, ?_⟩
  have e2 : a + b * y ^ 4 = ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b / s ^ 4 := by
    rw [key]; field_simp
  rw [e2]
  generalize eA : (s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2 = A at *
  generalize eB : (s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2 = B at *
  generalize P.pow x m = z at *
  field_simp
  subst eA eB
  ring

private theorem quartic_expansion_integral_holds [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.conditions rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.body
      rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.result rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.integrals := by
  refine quartic_expansion_holds_of_laws L rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.conditions rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body (fun env t hc hF => ?_) (fun _ => rfl)
  have hQuarter : ∃ k : ℤ, env "n" * (4:𝕜)⁻¹ = k := by
    simpa only [quarticIntegralCondition, rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder, ite_true, AllConditionsHold, ConditionHolds, exprValue,
      zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat] using hc.1.2
  obtain ⟨k,hk⟩ := hQuarter
  have hn : P.powDefined t (env "n") := by
    simp only [rubi01_01_03_02Rule041XPowerOverBinomialExpansion,TermIsDefined,exprValue,Expr.closed,Bool.and_false,Bool.false_eq_true,
      false_and,false_or,true_and,and_true,Function.update_of_ne (by decide : "n" ≠ "x"), Function.update_self] at hF
    exact hF.2.1
  exact ⟨hc.2,hF,quartic_coordinate_of_integer L k (L.pow.ne_zero _ _ hn) hk⟩

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder_holds_off_all_cuts : rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning,rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.heads,rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads],
    fun E _ => quartic_expansion_integral_holds (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder_holds_real : rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning,rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder.heads,rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads], fun E _ => ?_⟩
  let L := InterpretationLawsNearPoint.realWithHeads E
  refine quartic_expansion_holds_of_laws L rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder.conditions rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body (fun env t hc hF => ?_) (fun _ => rfl)
  refine ⟨hc.2,hF,?_⟩
  have hPos {e : ℝ} (hd : (PowerExtension.realWithHeads E).powDefined t e)
      (he : ¬∃ k : ℤ, e = k) : QuarticCoordinate (PowerExtension.realWithHeads E) t (env "n") := by
    rcases hd with hp | ⟨_,⟨k,hk⟩⟩
    · exact quartic_coordinate_real E hp
    · exact (he ⟨k,hk⟩).elim
  simp only [rubi01_01_03_02Rule041XPowerOverBinomialExpansion,TermIsDefined,exprValue,Expr.closed,Bool.and_false,Bool.false_eq_true,
    false_and,false_or,true_and,and_true,Function.update_of_ne (by decide : "n" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_self] at hF
  rcases hc.1 with hk | hc
  · obtain ⟨k,hk⟩ : ∃ k : ℤ, env "n" * (4:ℝ)⁻¹ = k := by
      simpa only [exprValue, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat] using hk.2
    exact quartic_coordinate_of_integer L k (L.pow.ne_zero _ _ hF.2.1) hk
  ·
    rcases hc with hn | hm
    · exact hPos hF.2.1 hn.2
    · exact hPos hF.1 hm.2

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder_holds_off_all_cuts : rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning,rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder.heads,rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads], fun E _ => ?_⟩
  refine ⟨branchCutsAreThin_of_moves (by decide),?_⟩
  let L := InterpretationLawsNearPoint.complexWithHeads E
  refine quartic_expansion_holds_of_laws L _ _ (fun env t hC hF => ?_) (fun env => ?_)
  · have h := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
    exact ⟨hC,(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.1,
      quartic_coordinate_complex E (h.2 (.var "x") (by simp)).2⟩
  · rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    exact evalWithPowers_undefinedOnBranchCutsOf _ _

/-- A source point outside the old order tests, with unit coefficients and scale. -/
theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder_instance :
    let E := quarticExampleHeads ℝ
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := quarticExampleEnv (1/2:ℝ)
    AllConditionsHold I P env rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralRealOrder.conditions ∧
      TermIsDefined I P env rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body := by
  dsimp only
  let L := InterpretationLawsNearPoint.realWithHeads (quarticExampleHeads ℝ)
  have hS := quartic_example_scales L rfl trivial (1/2:ℝ)
  have hp (e : ℝ) : (PowerExtension.realWithHeads (quarticExampleHeads ℝ)).powDefined 1 e :=
    .inl (by norm_num)
  have hv (e : ℝ) : (PowerExtension.realWithHeads (quarticExampleHeads ℝ)).pow 1 e = 1 :=
    Real.one_rpow _
  constructor
  · refine ⟨Or.inr (Or.inl ⟨trivial, ?_⟩), hS⟩
    change ¬∃ k : ℤ, (1/2:ℝ) = (k:ℝ)
    rintro ⟨k, hk⟩
    have h : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2:ℝ) * k = 1 by rw [← hk]; norm_num)
    omega
  · norm_num [rubi01_01_03_02Rule041XPowerOverBinomialExpansion, quarticExampleEnv, TermIsDefined, exprValue, Expr.closed, hp, hv]

/-- A source point outside the old order tests, with unit coefficients and scale. -/
theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder_instance :
    let E := quarticExampleHeads ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := quarticExampleEnv (0:ℂ)
    AllConditionsHold I P env rubi01_01_03_02Rule041XPowerOverBinomialExpansionWithoutOrder.conditions ∧
      TermIsDefined I P env rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body := by
  dsimp only
  let L := InterpretationLawsNearPoint.complexWithHeads (quarticExampleHeads ℂ)
  have hS := quartic_example_scales L rfl trivial (0:ℂ)
  have hp (e : ℂ) : (PowerExtension.complexWithHeads (quarticExampleHeads ℂ)).powDefined 1 e :=
    .inl (by norm_num [Complex.mem_slitPlane_iff])
  have hv (e : ℂ) : (PowerExtension.complexWithHeads (quarticExampleHeads ℂ)).pow 1 e = 1 :=
    Complex.one_cpow _
  constructor
  · refine ⟨(show ConditionHolds _ _ (quarticExampleEnv (0:ℂ)) quarticIntegralCondition from ?_), hS⟩
    simp [quarticIntegralCondition, quarticExampleEnv, ConditionHolds, TermIsDefined, exprValue]
    exact ⟨0, by simp⟩
  · norm_num [rubi01_01_03_02Rule041XPowerOverBinomialExpansion, quarticExampleEnv, TermIsDefined, exprValue, Expr.closed, hp, hv]

/-- A source point outside the old order tests, with unit coefficients and scale. -/
theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder_instance :
    let E := quarticExampleHeads ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := quarticExampleEnv (2:ℂ)
    AllConditionsHold I P env rubi01_01_03_02Rule041XPowerOverBinomialExpansionGeneralComplexOrder.conditions ∧
      TermIsDefined I P env rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body := by
  dsimp only
  let L := InterpretationLawsNearPoint.complexWithHeads (quarticExampleHeads ℂ)
  have hS := quartic_example_scales L rfl trivial (2:ℂ)
  have hp (e : ℂ) : (PowerExtension.complexWithHeads (quarticExampleHeads ℂ)).powDefined 1 e :=
    .inl (by norm_num [Complex.mem_slitPlane_iff])
  have hv (e : ℂ) : (PowerExtension.complexWithHeads (quarticExampleHeads ℂ)).pow 1 e = 1 :=
    Complex.one_cpow _
  constructor
  · exact hS
  · norm_num [rubi01_01_03_02Rule041XPowerOverBinomialExpansion, quarticExampleEnv, TermIsDefined, exprValue, Expr.closed, hp, hv]

end OSR.Rubi
