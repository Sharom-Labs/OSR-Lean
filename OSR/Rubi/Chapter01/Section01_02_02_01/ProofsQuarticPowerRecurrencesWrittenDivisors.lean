module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quartic power recurrences on the domain of their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep only the scalar divisors; the source power controls the varying factors. -/
def rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_02_01Rule023QuarticPowerReduction with
  id := "integration.rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:23"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors.conditions rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors.body rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors.result rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_01Rule023QuarticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors, rubi01_02_02_01Rule023QuarticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H2, hn7⟩ := hc
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow
      (b * x ^ 2 + c * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 hF rfl
      (by push_cast; ring) (by simp)
  have hp3 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow
      (b * x ^ 2 + c * x ^ 4) p) 1 0 hF rfl (by push_cast; ring) (by simp)
  simp only [hp2.2, hp3.2]
  have hn3 : x ^ 2 ≠ 0 := by
    rw [show x ^ 2 = x ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hn6 := mul_ne_zero H2 hn7
  have hn5 := mul_ne_zero hn6 (pow_ne_zero 3 hn1)
  refine ⟨⟨hF, hn3⟩, ⟨⟨hp2.1, hn5⟩, hn6⟩, ?_⟩
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X at *
  generalize eD1 : 4 * p + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Rule023QuarticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep only the scalar divisors; the source power controls the varying factors. -/
def rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_02_01Rule026QuarticPowerReduction with
  id := "integration.rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:26"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors.conditions
      rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors.body
        rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors.result
      rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors, rubi01_02_02_01Rule026QuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x ^ 2 = 0 ∨ P.powDefined (x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬p + 1 = 0) ∧ ¬x = 0 ∨ P.powDefined (2 * b * (p + 1) * x) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Rule026QuarticPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Keep only the scalar divisors; the source power controls the varying factors. -/
def rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_02_01Rule029QuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:29"
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors.body rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_01Rule029QuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_01Rule029QuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hn2 : 4 * p + 1 ≠ 0 := hc
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Rule029QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep only the scalar divisors; the source power controls the varying factors. -/
def rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:4"
  conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors.body rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors.result
        rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hn2 : 4 * p + 1 ≠ 0 := hc
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep only the scalar divisors; the source power controls the varying factors. -/
def rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule := { rubi01_02_02_01Rule030QuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:5"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors.body
      rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_01Rule030QuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hD, ha, hp⟩ := hcs
  have hQ0 := K.ne_zero _ _ hF.self_of_nhds
  have hQ := hF.mono fun x h => K.defined_add_one h
  refine ⟨hQ, fun Φ h1 => ⟨⟨hQ, Or.inl ⟨⟨ha, hp⟩, hD⟩⟩, ?_⟩⟩
  have d1 := K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hQ.self_of_nhds
    ((((hasDerivAt_pow 2 t).const_mul b).const_add a).add ((hasDerivAt_pow 4 t).const_mul c))
  have d2 : HasDerivAt (fun v => v * (b ^ 2 + -(2 * a * c) + b * c * v ^ 2))
      (b ^ 2 + -(2 * a * c) + 3 * b * c * t ^ 2) t :=
    ((hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_mul (b * c)).const_add _)).congr_deriv
      (by push_cast; ring)
  have ha0 := ha
  refine (((d2.mul d1).mul_const _).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [K.pow_add_one p hQ0]
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = U
  generalize hs : b ^ 2 + -(4 * a * c) = s at *
  generalize hz : a + b * t ^ 2 + c * t ^ 4 = z at *
  field_simp
  push_cast
  subst hs hz
  ring

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Rule030QuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
