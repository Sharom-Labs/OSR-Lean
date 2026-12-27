module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules030To042WithPowersOfQuadraticInCosOrSin
public import OSR.Toolkit.MonomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.4.2 #37: rewriting as the same integral. -/
theorem rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.conditions
      rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.body rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.result
      rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_real : rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_complex : rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_02Rule037TwoPowersOfLinearInSinTimesQuadraticInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.4.2 #38: rewriting as the same integral. -/
theorem rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.conditions
      rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.body rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.result
      rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_real : rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_complex : rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_02Rule038TwoPowersOfLinearInSinTimesQuadraticBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate : CalculusRule := { rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewriting with
  id := rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "b") (.int 0)))] }

theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
        rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := I.sin (e + f * x)) (e := p + -1) (r := P.pow (I.sin (e + f * x)) p *
      (I.sin (e + f * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (b * P.pow (I.sin (e + f * x)) p) m := (show b * P.pow (I.sin
      (e + f * x)) p = b * P.pow (I.sin (e + f * x)) p by ring) ▸ H2
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination P.pow (I.sin (e + f * x)) p * h)
  have hl1 : P.powDefined (b * I.sin (e + f * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H1 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := b * P.pow (I.sin (e + f * x)) p) (e := m + -1) (r := P.pow (b * P.pow
      (I.sin (e + f * x)) p) m * (b * P.pow (I.sin (e + f * x)) p)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.sin (e + f * x)) (e := m * p + -1) (r := P.pow (b * I.sin
      (e + f * x)) (m * p) * (b * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨hl1, H3⟩, ⟨⟨H1, H2⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.sin (e + f * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.sin (e + f * x)) p ≠ 0 := (L.pow_ne H1)
  have hx3 : I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow X1 p = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize P.pow (b * X2) m = X4 at *
  generalize P.pow (b * X1) (m * p) = X5 at *
  generalize I.cos (e + f * x) = X6 at *
  field_simp
  ring

theorem rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real : rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule039SinPowerTimesPowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate : CalculusRule := { rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewriting with
  id := rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "b") (.int 0)))] }

theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.conditions rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.body
        rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.result rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate, rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := I.cos (e + f * x)) (e := p + -1) (r := P.pow (I.cos (e + f * x)) p *
      (I.cos (e + f * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (b * P.pow (I.cos (e + f * x)) p) m := (show b * P.pow (I.cos
      (e + f * x)) p = b * P.pow (I.cos (e + f * x)) p by ring) ▸ H2
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination P.pow (I.cos (e + f * x)) p * h)
  have hl1 : P.powDefined (b * I.cos (e + f * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H1 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := b * P.pow (I.cos (e + f * x)) p) (e := m + -1) (r := P.pow (b * P.pow
      (I.cos (e + f * x)) p) m * (b * P.pow (I.cos (e + f * x)) p)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.cos (e + f * x)) (e := m * p + -1) (r := P.pow (b * I.cos
      (e + f * x)) (m * p) * (b * I.cos (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨hl1, H3⟩, ⟨⟨H1, H2⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (b * I.cos (e + f * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.cos (e + f * x)) p ≠ 0 := (L.pow_ne H1)
  have hx3 : I.cos (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow X1 p = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize P.pow (b * X2) m = X4 at *
  generalize P.pow (b * X1) (m * p) = X5 at *
  generalize I.sin (e + f * x) = X6 at *
  field_simp
  ring

theorem rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate_holds_real : rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule040CosPowerTimesPowerOfLinearInCosTimesQuadraticInCosRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
