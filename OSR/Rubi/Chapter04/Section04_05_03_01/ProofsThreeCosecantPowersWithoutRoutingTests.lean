module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Transfer of three affine cosecant powers on the source domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The two base identities and integral orders suffice without nonzero routing tests. -/
def rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests : CalculusRule := { rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewriting with
  id := "integration.rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):45"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"), .int (.var "n"), .int (.var "p")] }

private theorem rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests.conditions rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests.body rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests.result
      rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests, rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "p" = p at *
  obtain ⟨h1, h2, ⟨m, rfl⟩, ⟨n, rfl⟩, ⟨p, rfl⟩⟩ := hc
  obtain ⟨⟨⟨hs, u0⟩, -, v0⟩, -, w0⟩ := hF
  have S0 := L.fn.csc_ne _ hs
  have e1 : (2 : 𝕜) * (m : 𝕜) = ((2 * m : ℤ) : 𝕜) := by push_cast; ring
  have e2 : (n : 𝕜) - m = ((n - m : ℤ) : 𝕜) := by push_cast; ring
  have e3 : (m : 𝕜) + n + p = ((m + n + p : ℤ) : 𝕜) := by push_cast; ring
  have h4 := L.fn.sq (e + f * x)
  simp only [e1, e2, e3, L.pow_int_defined_iff_ne_zero, L.pow_int, L.fn.csc_eq] at u0 v0 w0 ⊢
  have a0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using h2
    simp [ha, hb] at u0
  have c0 : c ≠ 0 := by
    intro hc
    have hd : d = 0 := by simpa [hc, a0] using h1
    simp [hc, hd] at v0
  have h3 : b * d = -(a * c) := by
    refine mul_left_cancel₀ a0 ?_
    linear_combination b * h1 + c * h2
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = t at *
  have i1 : a + b * s⁻¹ = (b + a * s) * s⁻¹ := by field_simp; ring
  have i2 : c + d * s⁻¹ = (d + c * s) * s⁻¹ := by field_simp; ring
  have i3 : A + B * s⁻¹ = (B + A * s) * s⁻¹ := by field_simp; ring
  rw [i1] at u0 ⊢
  rw [i2] at v0 ⊢
  rw [i3] at w0 ⊢
  replace u0 := left_ne_zero_of_mul u0
  replace v0 := left_ne_zero_of_mul v0
  replace w0 := left_ne_zero_of_mul w0
  have h5 : -(a * c) * t ^ 2 = (b + a * s) * (d + c * s) := by
    linear_combination (-(a * c)) * h4 - h3 - s * h1
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero u0 v0 (by rw [← h5]; ring)
  have ac := neg_ne_zero.2 (mul_ne_zero a0 c0)
  refine ⟨⟨⟨⟨t0, v0⟩, w0⟩, S0, zpow_ne_zero _ S0⟩, ac, ?_⟩
  have h6 : (-(a * c)) ^ m * t ^ (2 * m) = (b + a * s) ^ m * (d + c * s) ^ m := by
    rw [zpow_mul, ← mul_zpow, ← mul_zpow, ← h5, zpow_ofNat]
  have s1 := zpow_ne_zero m S0
  have s2 := zpow_ne_zero n S0
  have s3 := zpow_ne_zero p S0
  have v1 := zpow_ne_zero m v0
  simp only [mul_zpow, inv_zpow, zpow_add₀ S0, zpow_sub₀ v0]
  have v2 := zpow_ne_zero n v0
  have w1 := zpow_ne_zero p w0
  generalize (-(a * c)) ^ m = k1 at *
  generalize t ^ (2 * m) = k2 at *
  generalize (b + a * s) ^ m = U at *
  generalize (d + c * s) ^ m = V at *
  generalize (d + c * s) ^ n = V' at *
  generalize (B + A * s) ^ p = W at *
  field_simp
  linear_combination h6

theorem rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests_holds_real : rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests_holds_of_laws InterpretationLaws.real

theorem rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests_holds_complex : rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingWithoutRoutingTests_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
