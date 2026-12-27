module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
public import OSR.Toolkit.MonomialPower
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.3 #12: the prefactor is locally constant. -/
theorem rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.conditions
    rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.body rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.result
      rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  simp only [fc.sec_eq, fc.csc_eq] at *
  have h5 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (a * FieldInterpretation.real.sin (e + f * x)) m :=
    h2.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  have h6 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.cos (e + f * x)) n :=
    h4.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  have ng : ∀ u p : ℝ, PowerExtension.real.powDefined u p →
      PowerExtension.real.powDefined u (-p) ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ := by
    intro u p h
    have := A.mul_int u p (-1) h
    simpa using this
  refine ⟨⟨h5.mono fun x h => (ng _ _ h).1, h6.mono fun x h => (ng _ _ h).1⟩,
    fun Φ h => ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ?_⟩⟩
  have p1 := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h5.self_of_nhds h2.self_of_nhds
  have p2 := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.cos (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h6.self_of_nhds h4.self_of_nhds
  have p3 := (p1.fun_mul p2).congr_deriv (show _ = (0 : ℝ) by ring)
  have ef : (fun v => PowerExtension.real.pow (a * (FieldInterpretation.real.sin (e + f * v))⁻¹) m *
      PowerExtension.real.pow (b * (FieldInterpretation.real.cos (e + f * v))⁻¹) n * PowerExtension.real.pow
        (a * FieldInterpretation.real.sin (e + f * v)) m *
      PowerExtension.real.pow (b * FieldInterpretation.real.cos (e + f * v)) n) = fun v =>
      PowerExtension.real.pow (a * FieldInterpretation.real.sin (e + f * v)) m * PowerExtension.real.pow
        (a * (FieldInterpretation.real.sin (e + f * v))⁻¹) m *
      (PowerExtension.real.pow (b * FieldInterpretation.real.cos (e + f * v)) n *
        PowerExtension.real.pow (b * (FieldInterpretation.real.cos (e + f * v))⁻¹) n) := by
    funext v
    ring
  rw [← ef] at p3
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero p3 h ?_
  have n1 := A.ne_zero _ _ h5.self_of_nhds
  have n2 := A.ne_zero _ _ h6.self_of_nhds
  rw [(ng _ _ h5.self_of_nhds).2, (ng _ _ h6.self_of_nhds).2]
  field_simp

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.conditions rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.body rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.result rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * 1) (r := P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + 1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerHasValue P (a ^ 2) (m + -1 * 1) _ := (PowerHasValue.of (Mo.sq (m + -1 * 1) (u :=
      a) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (a * I.sin (e + f * x)) (m + -1 * 1) ((P.pow (a * (I.sin (e + f * x))⁻¹) m *
      (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1)) := (Mo.mul
      (Mo.inv hp1) hc1).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := a * I.sin (e + f * x)) (e := m + -1 * 1) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2)
      (m + -1 * 1)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn4 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show b * (I.cos (e + f * x))⁻¹ = b * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hc2 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn4)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (b * I.cos (e + f * x)) (n + 1) ((P.pow (b * (I.cos (e + f * x))⁻¹) n * (b *
      (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1)) := (Mo.mul (Mo.inv hp2) hc2).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); have hz1 : b ≠ 0 :=
        hn4; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * 1 + -1) (r := P.pow (a *
      (I.sin (e + f * x))⁻¹) m * ((a * (I.sin (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + 1 + -1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n) 1 0 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp7 := L.shift (v := a * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1) *
      (a * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1) * (b * I.cos
      (e + f * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.shift (v := a * I.sin (e + f * x)) (e := -1 * m) (r := ((P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1))⁻¹ *
      (a * I.sin (e + f * x))⁻¹) (-1) (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.shift (v := b * I.cos (e + f * x)) (e := -1 * n) (r := ((P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1))⁻¹ * (b * I.cos
      (e + f * x))) (-1) 1 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  have hn7 : b ^ 2 ≠ 0 := by
    rw [show b ^ 2 = b ^ 2 by ring]
    exact pow_ne_zero _ hn4
  refine ⟨⟨hp9.1, hp10.1⟩, ⟨⟨⟨⟨⟨hn7, H1, hp1.1⟩, H3, hp2.1⟩, hp3.1⟩, hp4.1⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hc3 : PowerHasValue P (a ^ 2) (m + -1 * 1) _ := (PowerHasValue.of (Mo.sq (m + -1 * 1) (u :=
      a) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm3 : PowerHasValue P (a ^ 2) (m + -1 * 1) (P.pow (a ^ 2) (m + -1 * 1)) := hc3.congr
      (by have hz0 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp11 := L.shift (v := a ^ 2) (e := m + -1 * 1) (r := P.pow (a ^ 2)
      (m + -1 * 1)) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hc4 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn4)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm4 : PowerHasValue P (b ^ 2) (n + 1) (P.pow (b ^ 2) (n + 1)) := hc4.congr (by
      have hz0 : b ≠ 0 := hn4; first | ring1 | (field_simp <;> ring))
  have hp12 := L.shift (v := b ^ 2) (e := n + 1) (r := P.pow (b ^ 2) (n + 1)) 1 0 hm4.1 rfl
      (by push_cast; ring) (by
          rw [hm4.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (a ^ 2) (m + -1 * 1) ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (a * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (b ^ 2) (n + 1) ≠ 0 := (L.pow_ne hc2.1)
  have hx6 : P.pow (b * (I.cos (e + f * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) m = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a ^ 2) (m + -1 * 1) = X5 at *
  generalize P.pow (b ^ 2) (n + 1) = X6 at *
  field_simp
  ring

theorem rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.HoldsForAllExponents .real := rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting_holds_of_laws InterpretationLaws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting with
  id := rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0), .or (.int (.var "n")) (.gt
      (.app2 .mul (.var "a") (.var "b")) (.int 0))] }

theorem rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.conditions rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.body
        rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.result rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, Ho1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := n) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n))⁻¹) (-1) 0 H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show b * (I.cos (e + f * x))⁻¹ = b * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : 1 / b ≠ 0 := by
    rw [show 1 / b = (1) / (b) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn3 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hc1 : PowerHasValue P (a / b) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / b) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm1 : PowerHasValue P (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) n ((P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow (a / b) n)) :=
      (Mo.mul (Mo.inv hp1) (Mo.mul (PowerHasValue.of H4) hc1)).congr (by
      have hz0 : a ≠ 0 := hn3; have hz1 : b ≠ 0 := hn1; have hz2 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); have hz3 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); first | ring1 |
        (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := n) (r := (P.pow (a *
      (I.sin (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow
      (a / b) n)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := (-n) + -1) (r := P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n) * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + -1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := n + -1) (r := (P.pow
      (a * (I.sin (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow
      (a / b) n) * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hp2.1⟩, ⟨⟨⟨⟨H1, H2⟩, H3, H4⟩, ⟨(L.fn.tan_of _
      (L.fn.sec_ne _ H3)), hp2.1⟩, mul_ne_zero (inv_ne_zero (inv_ne_zero ((L.pow_ne H2))))
      (mul_ne_zero ((L.pow_ne H4)) ((L.pow_ne hc1.1)))⟩, ⟨fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl,
      fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl⟩, fun _ => FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _
      (L.fn.sec_ne _ H3)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (a / b) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / b) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerHasValue P (a / b) n (P.pow (a / b) n) := hc2.congr (by
      have hz0 : b ≠ 0 := hn1; have hz1 : a ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := a / b) (e := n) (r := P.pow (a / b) n) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (a / b) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (a * (I.sin (e + f * x))⁻¹) (-n) ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (b * (I.cos (e + f * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) (-n) = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a / b) n = X5 at *
  field_simp
  ring

theorem rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate_holds_real : rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
