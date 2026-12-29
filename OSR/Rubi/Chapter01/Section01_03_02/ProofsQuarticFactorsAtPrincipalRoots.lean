module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsUnsplitQuadraticFactors
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.Toolkit.SubstitutionDomain

@[expose] public noncomputable section

/-! # Quartic factorization with principal values of constant roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit UnsplitQuartics

private def principalQuarticRadicand002 : Expr := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1)))))

/-- The written constant root is principal; it need not avoid the negative real axis. -/
def rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot : CalculusRule := { rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients with
  id := "integration.rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot"
  legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2"
  offCutComplex := []
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.heads : List HeadSemantics := []

private def quarticChart002 := rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.withRootAsParameter principalQuarticRadicand002 "S"

private theorem quarticChart002_holds (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" quarticChart002.conditions quarticChart002.body quarticChart002.result quarticChart002.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (config := {decide := true}) only [quarticChart002, principalQuarticRadicand002, CalculusRule.withRootAsParameter,
    CalculusRule.mapExpressions, Condition.replaceConstant, Expr.replaceConstant, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor,
    UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv,
    UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, List.map_cons, List.map_nil, ite_true, ite_false] at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true] at ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "S" = S at *
  obtain ⟨hS, ⟨k, rfl⟩, hbal, ha, hb, hd, he⟩ := hc
  have hbal' : a * d^2 = b^2 * e := by linear_combination hbal
  have hr : S^2 = d^2 + 8*(b*d⁻¹)*e^2 + -4*c*e := by
    have ad : a = b^2 * e / d^2 := (eq_div_iff (pow_ne_zero _ hd)).2 hbal'
    rw [ad] at hS
    have hSq := hS.2
    field_simp at hSq ⊢
    linear_combination hSq
  have eq := quartic_factor_product (x := x) (c := c) (r := S) hd he hbal' hr
  simp only [one_mul, zero_mul, add_zero] at eq
  let A := b * d⁻¹ + (d + S) * (2 * e)⁻¹ * x + x^2
  let B := b * d⁻¹ + (d + -1*S) * (2 * e)⁻¹ * x + x^2
  have he2 := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) he
  have hq := L.pow.ne_zero _ _ hF.2
  have hprod : e * (A * B) ≠ 0 := eq.symm ▸ hq
  have ha' : A ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have hb' : B ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have pa := L.pow.int_defined A k ha'
  have pb := L.pow.int_defined B k hb'
  have pe := L.pow.int_defined e k he
  have ei : (PowerExtension.complexWithHeads E).pow e k = e ^ k := L.pow.pow_int _ _
  have ai : (PowerExtension.complexWithHeads E).pow A k = A ^ k := L.pow.pow_int _ _
  have bi : (PowerExtension.complexWithHeads E).pow B k = B ^ k := L.pow.pow_int _ _
  have qi := L.pow.pow_int (e * (A * B)) k
  dsimp [A, B] at pa pb ai bi qi
  refine ⟨by tauto, by tauto, ?_⟩
  rw [← eq, qi, ei, ai, bi, mul_zpow, mul_zpow]
  ring

theorem rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot_holds_complex :
    rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.HoldsForAllExponentsWithHeads rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter principalQuarticRadicand002 "S" (by decide) ?_
    ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.heads], fun E _ => quarticChart002_holds E⟩
  intro E env hc
  have hs := List.forall_iff_forall_mem.mpr hc
  simp [List.Forall, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Expr.closed, evalWithPowers, intValue?_eq_some_iff] at hs
  simp [principalQuarticRadicand002, HasValueOffCuts, Expr.closed, evalWithPowers, intValue?_eq_some_iff,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add,
    UnsplitQuartics.mul, UnsplitQuartics.v]
  tauto

private def principalQuarticRadicand003 : Expr := (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1)))))

/-- The written constant root is principal; it need not avoid the negative real axis. -/
def rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot : CalculusRule := { rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients with
  id := "integration.rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot"
  legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3"
  offCutComplex := []
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.heads : List HeadSemantics := []

private def quarticChart003 := rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.withRootAsParameter principalQuarticRadicand003 "S"

private theorem quarticChart003_holds (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" quarticChart003.conditions quarticChart003.body quarticChart003.result quarticChart003.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (config := {decide := true}) only [quarticChart003, principalQuarticRadicand003, CalculusRule.withRootAsParameter,
    CalculusRule.mapExpressions, Condition.replaceConstant, Expr.replaceConstant, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor,
    UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv,
    UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, List.map_cons, List.map_nil, ite_true, ite_false] at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true] at ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p, env "S" = S at *
  obtain ⟨hS, ⟨k, rfl⟩, hbal, hb, hd, he⟩ := hc
  have hbal' : a * d^2 = b^2 * e := by linear_combination hbal
  have hr : S^2 = d^2 + 8*(b*d⁻¹)*e^2 + -4*0*e := by
    have ad : a = b^2 * e / d^2 := (eq_div_iff (pow_ne_zero _ hd)).2 hbal'
    rw [ad] at hS
    have hSq := hS.2
    field_simp at hSq ⊢
    linear_combination hSq
  have eq := quartic_factor_product (x := x) (c := 0) (r := S) hd he hbal' hr
  simp only [one_mul, zero_mul, add_zero] at eq
  let A := b * d⁻¹ + (d + S) * (2 * e)⁻¹ * x + x^2
  let B := b * d⁻¹ + (d + -1*S) * (2 * e)⁻¹ * x + x^2
  have he2 := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) he
  have hq := L.pow.ne_zero _ _ hF.2
  have hprod : e * (A * B) ≠ 0 := eq.symm ▸ hq
  have ha' : A ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have hb' : B ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have pa := L.pow.int_defined A k ha'
  have pb := L.pow.int_defined B k hb'
  have pe := L.pow.int_defined e k he
  have ei : (PowerExtension.complexWithHeads E).pow e k = e ^ k := L.pow.pow_int _ _
  have ai : (PowerExtension.complexWithHeads E).pow A k = A ^ k := L.pow.pow_int _ _
  have bi : (PowerExtension.complexWithHeads E).pow B k = B ^ k := L.pow.pow_int _ _
  have qi := L.pow.pow_int (e * (A * B)) k
  dsimp [A, B] at pa pb ai bi qi
  refine ⟨by tauto, by tauto, ?_⟩
  rw [← eq, qi, ei, ai, bi, mul_zpow, mul_zpow]
  ring

theorem rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot_holds_complex :
    rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.HoldsForAllExponentsWithHeads rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter principalQuarticRadicand003 "S" (by decide) ?_
    ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.heads], fun E _ => quarticChart003_holds E⟩
  intro E env hc
  have hs := List.forall_iff_forall_mem.mpr hc
  simp [List.Forall, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Expr.closed, evalWithPowers, intValue?_eq_some_iff] at hs
  simp [principalQuarticRadicand003, HasValueOffCuts, Expr.closed, evalWithPowers, intValue?_eq_some_iff,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add,
    UnsplitQuartics.mul, UnsplitQuartics.v]
  tauto

private def principalQuarticRadicand006 : Expr := disc (v "c")

/-- The written constant root is principal; it need not avoid the negative real axis. -/
def rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot : CalculusRule := { rubi01_03_02Rule006UnsplitQuadraticFactors with
  id := "integration.rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot"
  legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6"
  offCutComplex := []
  conditions := [.eq (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot.heads : List HeadSemantics := []

private def quarticChart006 := rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot.withRootAsParameter principalQuarticRadicand006 "S"

private theorem quarticChart006_holds (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" quarticChart006.conditions quarticChart006.body quarticChart006.result quarticChart006.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (config := {decide := true}) only [quarticChart006, principalQuarticRadicand006, CalculusRule.withRootAsParameter,
    CalculusRule.mapExpressions, Condition.replaceConstant, Expr.replaceConstant, rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot, rubi01_03_02Rule006UnsplitQuadraticFactors, rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor,
    UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv,
    UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, List.map_cons, List.map_nil, ite_true, ite_false] at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true] at ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "S" = S at *
  obtain ⟨hS, hbal, hd, he⟩ := hc
  have hr : S^2 = d^2 + 8*(b*d⁻¹)*e^2 + -4*c*e := by
    linear_combination hS.2
  have eq := quartic_factor_product (x := x) (c := c) (r := S) hd he hbal hr
  simp only [one_mul, zero_mul, add_zero] at eq ⊢
  rw [eq]
  have he2 := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) he
  tauto

theorem rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot_holds_complex :
    rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot.HoldsForAllExponentsWithHeads rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter principalQuarticRadicand006 "S" (by decide) ?_
    ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot.heads], fun E _ => quarticChart006_holds E⟩
  intro E env hc
  have hs := List.forall_iff_forall_mem.mpr hc
  simp [List.Forall, rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Expr.closed, evalWithPowers, intValue?_eq_some_iff] at hs
  simp [principalQuarticRadicand006, HasValueOffCuts, Expr.closed, evalWithPowers, intValue?_eq_some_iff,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add,
    UnsplitQuartics.mul, UnsplitQuartics.v]
  tauto

private def principalQuarticRadicand007 : Expr := disc (.int 0)

/-- The written constant root is principal; it need not avoid the negative real axis. -/
def rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot : CalculusRule := { rubi01_03_02Rule007UnsplitQuadraticFactors with
  id := "integration.rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot"
  legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7"
  offCutComplex := []
  conditions := [.eq (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot.heads : List HeadSemantics := []

private def quarticChart007 := rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot.withRootAsParameter principalQuarticRadicand007 "S"

private theorem quarticChart007_holds (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" quarticChart007.conditions quarticChart007.body quarticChart007.result quarticChart007.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (config := {decide := true}) only [quarticChart007, principalQuarticRadicand007, CalculusRule.withRootAsParameter,
    CalculusRule.mapExpressions, Condition.replaceConstant, Expr.replaceConstant, rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot, rubi01_03_02Rule007UnsplitQuadraticFactors, rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor,
    UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv,
    UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, List.map_cons, List.map_nil, ite_true, ite_false] at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true] at ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p, env "S" = S at *
  obtain ⟨hS, hbal, hd, he⟩ := hc
  have hr : S^2 = d^2 + 8*(b*d⁻¹)*e^2 + -4*0*e := by
    linear_combination hS.2
  have eq := quartic_factor_product (x := x) (c := 0) (r := S) hd he hbal hr
  simp only [one_mul, zero_mul, add_zero] at eq ⊢
  rw [eq]
  have he2 := mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) he
  tauto

theorem rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot_holds_complex :
    rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot.HoldsForAllExponentsWithHeads rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter principalQuarticRadicand007 "S" (by decide) ?_
    ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot.heads], fun E _ => quarticChart007_holds E⟩
  intro E env hc
  have hs := List.forall_iff_forall_mem.mpr hc
  simp [List.Forall, rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Expr.closed, evalWithPowers, intValue?_eq_some_iff] at hs
  simp [principalQuarticRadicand007, HasValueOffCuts, Expr.closed, evalWithPowers, intValue?_eq_some_iff,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add,
    UnsplitQuartics.mul, UnsplitQuartics.v]
  tauto

/-- The cross-check's negative constant discriminant is on the domain of the principal rule. -/
example :
    let env : String → ℂ := fun n => if n = "b" ∨ n = "p" then -1 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.conditions, ConditionHoldsWithPrincipalValues I P PrincipalDomain.complex env c) ∧
      TermIsDefined I P env rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.body ∧ evalWithPowers I P env principalQuarticRadicand002 = (-11 : ℂ) := by
  have L := InterpretationLaws.complexWithHeads { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  simp [List.forall_mem_cons, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAtPrincipalRoot, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients, 
    principalQuarticRadicand002, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff, L.pow.pow_neg_one,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, UnsplitQuartics.sq, UnsplitQuartics.inv]
  norm_num [L.pow.pow_two, L.pow.pow_int]
  all_goals norm_num [PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]


/-- The cross-check's negative constant discriminant is on the domain of the principal rule. -/
example :
    let env : String → ℂ := fun n => if n = "b" ∨ n = "p" then -1 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.conditions, ConditionHoldsWithPrincipalValues I P PrincipalDomain.complex env c) ∧
      TermIsDefined I P env rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot.body ∧ evalWithPowers I P env principalQuarticRadicand003 = (-7 : ℂ) := by
  have L := InterpretationLaws.complexWithHeads { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  simp [List.forall_mem_cons, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAtPrincipalRoot, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients, 
    principalQuarticRadicand003, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff, L.pow.pow_neg_one,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, UnsplitQuartics.sq, UnsplitQuartics.inv]
  norm_num [L.pow.pow_two, L.pow.pow_int]
  all_goals norm_num [PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]


/-- The cross-check's negative constant discriminant is on the domain of the principal rule. -/
example :
    let env : String → ℂ := fun n => if n = "b" ∨ n = "p" then -1 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot.conditions, ConditionHoldsWithPrincipalValues I P PrincipalDomain.complex env c) ∧
      TermIsDefined I P env rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot.body ∧ evalWithPowers I P env principalQuarticRadicand006 = (-11 : ℂ) := by
  have L := InterpretationLaws.complexWithHeads { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  simp [List.forall_mem_cons, rubi01_03_02Rule006UnsplitQuadraticFactorsAtPrincipalRoot, rubi01_03_02Rule006UnsplitQuadraticFactors, rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients, 
    principalQuarticRadicand006, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff, L.pow.pow_neg_one,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, UnsplitQuartics.sq, UnsplitQuartics.inv]
  norm_num [L.pow.pow_two, L.pow.pow_int]
  all_goals norm_num [PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]


/-- The cross-check's negative constant discriminant is on the domain of the principal rule. -/
example :
    let env : String → ℂ := fun n => if n = "b" ∨ n = "p" then -1 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot.conditions, ConditionHoldsWithPrincipalValues I P PrincipalDomain.complex env c) ∧
      TermIsDefined I P env rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot.body ∧ evalWithPowers I P env principalQuarticRadicand007 = (-7 : ℂ) := by
  have L := InterpretationLaws.complexWithHeads { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  simp [List.forall_mem_cons, rubi01_03_02Rule007UnsplitQuadraticFactorsAtPrincipalRoot, rubi01_03_02Rule007UnsplitQuadraticFactors, rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients, 
    principalQuarticRadicand007, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Expr.closed, PrincipalDomain.complex, intValue?_eq_some_iff, L.pow.pow_neg_one,
    UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v, UnsplitQuartics.sq, UnsplitQuartics.inv]
  norm_num [L.pow.pow_two, L.pow.pow_int]
  all_goals norm_num [PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]


end OSR.Rubi
