module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Raising and lowering one quadratic power at the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The order selection is unnecessary; only the written scalar divisor must be nonzero. -/
def rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor : CalculusRule := { rubi01_02_01_01Rule014QuadraticPowerReduction with
  id := "integration.rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:14"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.conditions rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.body
        rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.result rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Rule014QuadraticPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H3, hn1⟩ := hc
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1)
    (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2))
    1 1 hF rfl (by push_cast; ring) (by simp)
  have hp3 : p + 1 + -1 = p := by ring
  simp only [hp3, hp2.2]
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (p + 1) * (4 * a
        * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨hp2.1, ⟨⟨hp2.1, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor_holds_real : rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor_instance_real :
    let env : String → ℝ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Rule014QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real]

theorem rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor_holds_complex : rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor_instance_complex :
    let env : String → ℂ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Rule014QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Rule014QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_two, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- The order selection is unnecessary; only the written scalar divisor must be nonzero. -/
def rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor : CalculusRule := { rubi01_02_01_01Rule015QuadraticPowerReduction with
  id := "integration.rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:15"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.conditions rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.body rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.result rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Rule015QuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H2, hn1⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn2 : 2 * c * (2 * p + 1) ≠ 0 := by
    rw [show 2 * c * (2 * p + 1) = 2 * c * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn3 : 2 * p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_real : rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_instance_real :
    let env : String → ℝ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Rule015QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real]

theorem rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_complex : rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor_instance_complex :
    let env : String → ℂ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Rule015QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Rule015QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_two, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- The order selection is unnecessary; only the written scalar divisor must be nonzero. -/
def rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor : CalculusRule := { rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction with
  id := "integration.rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:5"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.conditions rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.body rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.result
        rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H3, hn3⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow
      (a + b * x + c * x ^ 2) (p) * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow
      (a + b * x + c * x ^ 2) (p) * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn2 := mul_ne_zero (mul_ne_zero (by norm_num : (2 : 𝕜) ≠ 0) H3) hn3
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x + c * x ^ 2) (p) = X1 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * (p) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor_holds_real : rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor_instance_real :
    let env : String → ℝ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real]

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor_holds_complex : rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor_instance_complex :
    let env : String → ℂ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_two, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- The order selection is unnecessary; only the written scalar divisor must be nonzero. -/
def rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor : CalculusRule := { rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction with
  id := "integration.rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:7"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.conditions rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.body
      rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.result rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hdisc, hp1⟩ := hcs
  refine ⟨hF.mono fun v hv => K.defined_add_one hv, fun Φ h1 =>
    ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hp1, hdisc⟩⟩, ?_⟩⟩
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hq : HasDerivAt (fun v => a + b * v + c * P.pow v 2) (b + c * (2 * t)) t := by
    have h : (fun v => a + b * v + c * P.pow v 2) = fun v => a + b * v + c * v ^ 2 :=
      funext fun v => by rw [K.pow_two]
    rw [h]
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c) using 1
    simp
  have hD := K.hasDerivAt_comp (f := fun v => a + b * v + c * P.pow v 2) (K.defined_add_one hQ0) hq
  have hL : HasDerivAt (fun v => b + 2 * c * v) (2 * c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * c)).const_add b
  have hi := K.mul_pow_neg_one (mul_ne_zero hp1 hdisc)
  convert ((hL.mul hD).mul_const (P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1))).add
    ((h1.const_mul (2 * c * (2 * p + 3) * P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1))).neg) using 1
  generalize P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one p hQn]
  generalize P.pow (a + b * t + c * P.pow t 2) p = X
  simp only [K.pow_two] at hi ⊢
  linear_combination (-X) * hi

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor_holds_real : rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor_instance_real :
    let env : String → ℝ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real]

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor_holds_complex : rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor_instance_complex :
    let env : String → ℂ := fun v => if v = "b" ∨ v = "p" then 0 else 1
    (∀ c ∈ rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor.body := by
  norm_num [rubi01_02_01_01Version4_16Rule007QuadraticPowerReductionAtWrittenDivisor, rubi01_02_01_01Version4_16Rule007QuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_two, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
