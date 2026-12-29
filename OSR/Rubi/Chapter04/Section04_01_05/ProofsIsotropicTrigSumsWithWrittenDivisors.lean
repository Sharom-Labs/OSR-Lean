module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Isotropic sine and cosine recurrences with only the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction with
  id := "integration.rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:9"
  conditions := [
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

theorem rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, H1, hn1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * (I.sin (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * ((a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1 + -1) (r := (P.pow (I.sin
      (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x) ^ 2)⁻¹) (-1) (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1' : n - 1 ≠ 0 := by convert hn1 using 1; ring
  have hx1 : P.pow (I.sin (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : d * (n + -1 * 1) * ((P.pow (I.sin (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x))⁻¹) ≠ 0 :=
      by
    rw [show d * (n + -1 * 1) * ((P.pow (I.sin (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x))⁻¹) =
        ((n - 1) * d) / (P.pow (I.sin (c + d * x)) (-n) * I.sin (c + d * x)) by
        (generalize P.pow (I.sin (c + d * x)) (-n) = X3 at *; generalize I.sin
          (c + d * x) = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1') (H1)) (mul_ne_zero ((L.pow_ne H5))
        ((L.pow.ne_zero _ _ H5)))
  refine ⟨⟨hp1.1, hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (inv_ne_zero
      ((L.pow.ne_zero _ _ H5)))⟩, ⟨hp1.1, hp2.1, hn2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.sin
      (c + d * x)) (-n) * I.sin (c + d * x) ^ 2) / (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)) ^ 2) hq2 ?_
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : n + -1 * 1 ≠ 0 := hn1
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X2 + b * X1) n = X4 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "b" then Complex.I else if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" then 0
      else if s = "m" then -2 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

def rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction with
  id := "integration.rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:10"
  conditions := [
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

theorem rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, H1, hn1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * (I.cos (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * ((a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1 + -1) (r := (P.pow (I.cos
      (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x) ^ 2)⁻¹) (-1) (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1' : n - 1 ≠ 0 := by convert hn1 using 1; ring
  have hx1 : P.pow (I.cos (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hx2 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : d * (n + -1 * 1) * ((P.pow (I.cos (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x))⁻¹) ≠ 0 :=
      by
    rw [show d * (n + -1 * 1) * ((P.pow (I.cos (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x))⁻¹) =
        ((n - 1) * d) / (P.pow (I.cos (c + d * x)) (-n) * I.cos (c + d * x)) by
        (generalize P.pow (I.cos (c + d * x)) (-n) = X3 at *; generalize I.cos
          (c + d * x) = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1') (H1)) (mul_ne_zero ((L.pow_ne H5))
        ((L.pow.ne_zero _ _ H5)))
  refine ⟨⟨hp1.1, hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (inv_ne_zero
      ((L.pow.ne_zero _ _ H5)))⟩, ⟨hp1.1, hp2.1, hn2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * (a ^ 2 + b ^ 2)) / (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ 2)
      (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * (I.sin (c + d * x) - 1) * (I.sin (c + d * x) + 1))) / (a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2) hq2 ?_
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : n + -1 * 1 ≠ 0 := hn1
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X1 + b * X2) n = X4 at *
  generalize eD1 : a * X1 + b * X2 = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "b" then Complex.I else if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" then 0
      else if s = "m" then -2 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

def rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction with
  id := "integration.rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:11"
  conditions := [
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, H1, hn1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := I.sin (c + d * x)) (e := n) (r := (P.pow (I.sin (c + d * x)) (-n))⁻¹)
      (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one])
  have hp2 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.sin (c + d * x)) (e := n + -1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * (I.sin (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + 1) (r := P.pow
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.sin (c + d * x)) (e := n + 1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * I.sin (c + d * x)) (-1) 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hv := L.pow.ne_zero _ _ H6
  have H4 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    simp [ha, hb] at hv
  have hx1 : P.pow (I.sin (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn2 : 2 * b * d * n * (P.pow (I.sin (c + d * x)) (-n))⁻¹ ≠ 0 := by
    rw [show 2 * b * d * n * (P.pow (I.sin (c + d * x)) (-n))⁻¹ = (2 * b * d * n) / (P.pow (I.sin
        (c + d * x)) (-n)) by
        (generalize P.pow (I.sin (c + d * x)) (-n) = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1)) (hn1))
        ((L.pow_ne H5))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H6,
      hp1.1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.sin
      (c + d * x)) (-n) * I.sin (c + d * x))) / (2 * b * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)))) hq2 ?_
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X2 + b * X1) n = X4 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "b" then Complex.I else if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" then 0
      else if s = "m" then -2 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

def rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction with
  id := "integration.rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:12"
  conditions := [
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, H1, hn1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := I.cos (c + d * x)) (e := n) (r := (P.pow (I.cos (c + d * x)) (-n))⁻¹)
      (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one])
  have hp2 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.cos (c + d * x)) (e := n + -1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * (I.cos (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + 1) (r := P.pow
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := I.cos (c + d * x)) (e := n + 1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * I.cos (c + d * x)) (-1) 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hv := L.pow.ne_zero _ _ H6
  have H3 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    simp [ha, hb] at hv
  have hx1 : P.pow (I.cos (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn2 : 2 * a * d * n * (P.pow (I.cos (c + d * x)) (-n))⁻¹ ≠ 0 := by
    rw [show 2 * a * d * n * (P.pow (I.cos (c + d * x)) (-n))⁻¹ = (2 * a * d * n) / (P.pow (I.cos
        (c + d * x)) (-n)) by
        (generalize P.pow (I.cos (c + d * x)) (-n) = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (hn1))
        ((L.pow_ne H5))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H6,
      hp1.1, hn2⟩, mul_ne_zero (by norm_num) (H3)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * I.cos (c + d * x))) / (2 * a * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)))) hq2 ?_
  have hx2 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X1 + b * X2) n = X4 at *
  generalize eD1 : a * X1 + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex : rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "b" then Complex.I else if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" then 0
      else if s = "m" then -2 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

end OSR.Rubi
