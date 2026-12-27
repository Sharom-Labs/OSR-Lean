module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Toolkit.MonomialPower
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.FactorReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.2 #14: the prefactor `(a cot)ᵐ (b tan)ᵐ` is locally constant. -/
theorem rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting_holds_real : rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.conditions
    rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.result
      rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨hm, hn⟩ := hcs
  have h5 : ∀ᶠ x in 𝓝 t, ∀ p, PowerExtension.real.powDefined (b * FieldInterpretation.real.tan (e + f * x)) p := by
    filter_upwards [h4] with x h p
    refine Or.inl (h.resolve_right ?_)
    rintro ⟨-, k, hk⟩
    exact hn k ((FieldInterpretation.real.toInt?_eq _ _).2 hk)
  refine ⟨⟨h3, h5.mono fun x h => h _⟩, fun Φ h => ⟨⟨⟨h1, h2⟩, h3, h5.mono fun x h => h _⟩, ?_⟩⟩
  have e1 : ∀ v, FieldInterpretation.real.fn .cot v = (FieldInterpretation.real.tan v)⁻¹ := fun v => by
    rw [fc.tan_eq, fc.cot_eq, mul_inv, inv_inv, mul_comm]
  simp only [e1] at *
  have c0 := fc.tan_ne _ h3.self_of_nhds
  have ht : HasDerivAt (fun v => FieldInterpretation.real.tan (e + f * v))
      ((FieldInterpretation.real.cos (e + f * t) ^ 2)⁻¹ * f) t := by
    simp only [fc.tan_eq]
    refine ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
      (((hasDerivAt_id' t).const_mul f).const_add e)).fun_mul
      ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add
      e)).fun_inv c0)).congr_deriv ?_
    have hs := fc.sq (e + f * t)
    field_simp
    linear_combination f * hs
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (g := b) (h := a) ht (h5.self_of_nhds m) h2.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (b * _) m)] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have hq := (A.add _ _ _ (h5.self_of_nhds m) (h5.self_of_nhds (n + -m))).2
  rw [show m + (n + -m) = n by ring] at hq
  rw [hq]
  ring

/-- Both powers on the written tangent base are defined at integral `m` or matching scale signs. -/
def rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains : CalculusRule :=
  { rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting with
    id := "integration.rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:14"
    conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "a") (.var "b")) (.int 0))] }

theorem rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains_holds_real : rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains.conditions
    rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains.body rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains.result
      rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains.integrals
  intro env hcs t hF
  simp [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains, rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have e1 : ∀ v, FieldInterpretation.real.fn .cot v = (FieldInterpretation.real.tan v)⁻¹ := fun v => by
    rw [fc.tan_eq, fc.cot_eq, mul_inv, inv_inv, mul_comm]
  have h5 : ∀ᶠ x in 𝓝 t, let z := b * FieldInterpretation.real.tan (e + f * x)
      PowerExtension.real.powDefined z m ∧ PowerExtension.real.powDefined z (n + -m) := by
    filter_upwards [h2, h4] with x hm' hn'
    dsimp only
    let u := FieldInterpretation.real.tan (e + f * x)
    change PowerExtension.real.powDefined (b * u) n at hn'
    have hbu := K.ne_zero _ _ hn'
    by_cases hpos : 0 < b * u
    · exact ⟨.inl hpos, .inl hpos⟩
    have hi : ∃ j : ℤ, m = j := hcs.elim (fun ⟨k, hk⟩ => ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 hk⟩) fun hab => by
      change 0 < a * b at hab
      rw [e1] at hm'
      change 0 < a * u⁻¹ ∨ a * u⁻¹ ≠ 0 ∧ ∃ j : ℤ, m = j at hm'
      refine (hm'.resolve_left fun hau => hpos ?_).2
      have hu := right_ne_zero_of_mul hbu
      have he : (a * u⁻¹) * (b * u) = a * b := by field_simp
      exact pos_of_mul_pos_left (by rwa [mul_comm, he]) hau.le
    obtain ⟨k, hk⟩ := hi
    exact ⟨hk ▸ K.int_defined _ _ hbu, K.defined_of_eq_add_int (-k) hn' (by simp [hk])⟩
  refine ⟨⟨h3, h5.mono fun _ h => h.2⟩, fun Φ h => ⟨⟨⟨h1, h2⟩, h3, h5.mono fun _ h => h.1⟩, ?_⟩⟩
  simp only [e1] at *
  have c0 := fc.tan_ne _ h3.self_of_nhds
  have ht : HasDerivAt (fun v => FieldInterpretation.real.tan (e + f * v))
      ((FieldInterpretation.real.cos (e + f * t) ^ 2)⁻¹ * f) t := by
    simp only [fc.tan_eq]
    refine ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
      (((hasDerivAt_id' t).const_mul f).const_add e)).fun_mul
      ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add
      e)).fun_inv c0)).congr_deriv ?_
    have hs := fc.sq (e + f * t)
    field_simp
    linear_combination f * hs
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (g := b) (h := a) ht (h5.self_of_nhds.1) h2.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (b * _) m)] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have hq := (A.add _ _ _ (h5.self_of_nhds.1) (h5.self_of_nhds.2)).2
  rw [show m + (n + -m) = n by ring] at hq
  rw [hq]
  ring

end

/-! Substitutions whose integrand is a monomial in two functions -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_02Rule013SinPowerTimesTanPowerRewriting with
  id := rubi04_01_00_02Rule013SinPowerTimesTanPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "a") (.var "b")) (.int 0)), .or (.int
      (.var "n")) (.nint (.var "m"))] }

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.conditions rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.body
        rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.result rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate, rubi04_01_00_02Rule013SinPowerTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hl1 : P.powDefined (a * I.sin (e + f * x)) n := Mo.powDefined_of_powDefined_not_int L.pow H1 Ho2
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hn2 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hc1 : PowerHasValue P (b / a) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / a) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hn7 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination a * h)
  have hm1 : PowerHasValue P (I.cos (e + f * x)) n ((P.pow (b * I.tan (e + f * x)) n)⁻¹ * (P.pow
      (a * I.sin (e + f * x)) n * P.pow (b / a) n)) := (Mo.mul (Mo.inv (PowerHasValue.of H3)) (Mo.mul
      (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : b ≠ 0 := hn3; have hz2 : I.sin (e + f * x) ≠ 0 :=
        hn7; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.tan (e + f * x)) n)⁻¹ *
      (P.pow (a * I.sin (e + f * x)) n * P.pow (b / a) n)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (e + f * x)) (e := n + -1) (r := (P.pow (b * I.tan
      (e + f * x)) n)⁻¹ * (P.pow (a * I.sin (e + f * x)) n * P.pow (b / a) n) * (I.cos
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := b * I.tan (e + f * x)) (e := n + -1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a * I.sin (e + f * x)) (e := n + -1) (r := P.pow (a * I.sin
      (e + f * x)) n * (a * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := a * I.sin (e + f * x)) (e := m + n) (r := P.pow (a * I.sin
      (e + f * x)) m * P.pow (a * I.sin (e + f * x)) n) 1 1 0 H1 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H3))) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨hp1.1, H2, H3⟩, hl1, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (b / a) n * f * n * ψ * (I.cos (e + f * x) - I.sin
      (e + f * x) * I.tan (e + f * x)))) / (I.sin (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq
      (e + f * x)) ?_
  have hc2 : PowerHasValue P (b / a) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / a) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerHasValue P (b / a) n (P.pow (b / a) n) := hc2.congr (by
      have hz0 : b ≠ 0 := hn3; have hz1 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := b / a) (e := n) (r := P.pow (b / a) n) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (a * I.sin (e + f * x)) n ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.tan (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx3 : P.pow (b / a) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hn11 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (a * X1) n = X6 at *
  generalize P.pow (b / a) n = X7 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate_holds_real : rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_02Rule014SinPowerTimesTanPowerRewriting with
  id := rubi04_01_00_02Rule014SinPowerTimesTanPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "a") (.var "b")) (.int 0)), .or (.int
      (.var "n")) (.nint (.var "m"))] }

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.conditions rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.body
        rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.result rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate, rubi04_01_00_02Rule014SinPowerTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hl1 : P.powDefined (a * I.sin (e + f * x)) (n + 1) := Mo.powDefined_of_powDefined_not_int L.pow H1 (exists_int_eq_or_of_integer_combination Ho2 Ho2 1 0 1
      (by push_cast; ring))
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hn2 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hc1 : PowerHasValue P (b / a) (n + 1) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 1 (by push_cast; ring))
      (1 / a) hn2 (by first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hn7 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination a * h)
  have hm1 : PowerHasValue P (I.cos (e + f * x)) (n + 1) ((P.pow (b * I.tan (e + f * x)) n * (b * I.tan
      (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow (b / a) (n + 1))) := (Mo.mul
      (Mo.inv hp1) (Mo.mul (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : b ≠ 0 := hn3; have hz2 : I.sin (e + f * x) ≠ 0 :=
        hn7; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow
      (b / a) (n + 1))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow
      (b / a) (n + 1)) * (I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (b * I.tan
      (e + f * x)) n) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (a * I.sin
      (e + f * x)) (n + 1) * (a * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := a * I.sin (e + f * x)) (e := m + n) (r := P.pow (a * I.sin
      (e + f * x)) m * P.pow (a * I.sin (e + f * x)) (n + 1) * (a * I.sin (e + f * x))⁻¹) 1 1
      (-1) H1 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp7 := L.shift (v := I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.tan (e + f * x)) n *
      (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow (b / a)
      (n + 1)) * (I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn9 : b * P.pow (a * I.sin (e + f * x)) (n + 1) ≠ 0 := by
    rw [show b * P.pow (a * I.sin (e + f * x)) (n + 1) = P.pow (a * I.sin (e + f * x))
        (n + 1) * b by ring]
    exact mul_ne_zero ((L.pow_ne hl1)) (hn3)
  refine ⟨⟨hp6.1, hp7.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H3))
      ((L.pow.ne_zero _ _ H3)))) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))) (inv_ne_zero
      ((L.fn.tan_ne _ H2)))⟩, ⟨⟨⟨hp2.1, H2, hp1.1⟩, hl1, hn9⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H2 rfl⟩,
      fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.sin (e + f * x)) m * P.pow (b * I.tan
      (e + f * x)) n * b * I.cos (e + f * x) * I.tan (e + f * x) - P.pow (b / a)
      (n + 1) * a * I.cos (e + f * x) * f * n * ψ - P.pow (b / a) (n + 1) * a * I.cos
      (e + f * x) * f * ψ + P.pow (b / a) (n + 1) * a * f * n * I.sin (e + f * x) * I.tan
      (e + f * x) * ψ + P.pow (b / a) (n + 1) * a * f * I.sin (e + f * x) * I.tan
      (e + f * x) * ψ) / (b * I.sin (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq (e + f * x)) ?_
  have hc2 : PowerHasValue P (b / a) (n + 1) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 1 (by push_cast; ring))
      (1 / a) hn2 (by first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerHasValue P (b / a) (n + 1) (P.pow (b / a) (n + 1)) := hc2.congr (by
      have hz0 : b ≠ 0 := hn3; have hz1 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp8 := L.shift (v := b / a) (e := n + 1) (r := P.pow (b / a) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (a * I.sin (e + f * x)) (n + 1) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.tan (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx3 : P.pow (b / a) (n + 1) ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hn12 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (a * X1) (n + 1) = X6 at *
  generalize P.pow (b / a) (n + 1) = X7 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate_holds_real : rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
