module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules004To013AndUnreleasedRules014To015
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

/-!
# Reductions and integration by parts without the selection tests

Rubi 4.17.3.0 7.1.3 #4, #5 and #13 and the unreleased rules #14 and #15 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR OSR.Calculus OSR.FractionalPower
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0 7.1.3 #5, without its selection tests: only `e = c^2 d` is left. -/
def rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions : CalculusRule := { rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction with
  id := rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.3 #5, without its selection tests"
  conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d"))] }

theorem rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions.conditions
      rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions.body rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions.result
      rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions, rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2)
    hbb.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h1).fun_neg)).fun_add ((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions_holds_real : rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions_holds_complex : rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionWithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.1.3 #4, without its selection tests: no condition is left. -/
def rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.3 #4, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.1.3 #13, without its selection tests: no condition is left. -/
def rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.3 #13, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.1.3 #14, without its selection tests: no condition is left. -/
def rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.1.3 #14, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result
        rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.1.3 #15, without its selection tests: no condition is left. -/
def rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.1.3 #15, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result
        rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
