module
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules084To089WithPowersOfXAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules046To054OfXPowerAndQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules061To062OfXPowerAndQuadraticBinomialByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section

/-! # Quadratic–quartic expansions shifting a monomial power by two

The original expansions shift exponents by integers. Nonzero `f` and `x` come
from the defined source power, not from an independent parameter test.
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The expansion requiring only the nonzero written divisor. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:84"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- The expansion requiring only the nonzero written divisor. -/
def rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:47"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- The expansion requiring only the nonzero written divisor. -/
def rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:61"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- The expansion requiring only the nonzero written divisor. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:62"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.result rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 4) (e := p + 1) (r := P.pow (a + c * x ^ 4) p * (a + c * x ^ 4)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, H8⟩, ⟨hp1.1, hp2.1⟩, H9⟩, ⟨hc, hc⟩, ?_⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (a + c * x ^ 4) p = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_real : rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_complex : rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.conditions rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.body rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.result rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H9⟩, ⟨hp1.1, hp2.1⟩, H10⟩, ⟨hc, hc⟩, ?_⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor_holds_real : rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real := rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor_holds_complex : rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions
      rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body
      rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.result rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_real : rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_complex : rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions
      rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body
      rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.result rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_real : rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_complex : rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside RUBI's original order tests. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside RUBI's original order tests. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisor, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside RUBI's original order tests. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside RUBI's original order tests. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
