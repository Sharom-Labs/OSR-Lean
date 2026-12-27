module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules003To004InClosedForm
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralLogHyperbolicDerivative

@[expose] public section

/-! # Closed forms for integral hyperbolic orders of a logarithm -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def integralLogHyperbolicOrder : Condition :=
  .or (.int (.app2 .mul (.var "b") (.var "d"))) (.eq (.var "n") (.int 0))

/-- Integral `b*d` cancels the logarithm jump; `n = 0` makes the logarithm constant. -/
def rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder : CalculusRule :=
  { rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts with
    id := "integration.rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder"
    offCutComplex := []
    conditions := integralLogHyperbolicOrder :: rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions }

noncomputable def rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  intro env hc t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hp2 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 2 = x ^ 2 := Complex.cpow_two x
  have hc' : ((∃ j : ℤ, env "b" * env "d" = j) ∨ env "n" = 0) ∧ (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1) ≠ 0 := by
    simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hp2,rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, integralLogHyperbolicOrder,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, L.pow.pow_int]
      at hc
    exact ⟨hc.1, hc.2.2⟩
  simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_neg_one, L.pow.pow_int] at hF ⊢
  simp only [hp2]
  let b := env "b"
  let d := env "d"
  let n := env "n"
  let D := b ^ 2 * d ^ 2 * n ^ 2 + -1
  have hn := hF.1.1
  have hl := hF.1.2
  have hden : D ≠ 0 := hc'.2
  refine ⟨⟨⟨⟨⟨hn, hl⟩, .of_forall fun _ => L.sinh_defined _⟩, Or.inl hden⟩,
    ⟨⟨hn, hl⟩, .of_forall fun _ => L.cosh_defined _⟩, Or.inl hden⟩, ?_⟩
  have ht := L.pow.ne_zero _ _ hn.self_of_nhds
  have hu : env "c" * t ^ n ≠ 0 := hl.self_of_nhds
  have ⟨hs, hh⟩ := log_coordinate_hyperbolic_derivatives_of_int_or_constant (A := d * env "a") hc'.1 hn.self_of_nhds hu
  let T (x : ℂ) := d * env "a" + b * d * Complex.log (env "c" * x ^ n)
  change HasDerivAt (fun v => Complex.sinh (T v)) (b * d * n * t⁻¹ * Complex.cosh (T t)) t at hs
  change HasDerivAt (fun v => Complex.cosh (T v)) (b * d * n * t⁻¹ * Complex.sinh (T t)) t at hh
  have hangle (y : ℂ) : d * (env "a" + b * I.ln (env "c" * P.pow y n)) = T y := by
    change d * (env "a" + b * Complex.log (env "c" * y ^ n)) = _
    dsimp only [T]
    ring
  have H := ((((hasDerivAt_id' t).mul hs).neg).mul_const D⁻¹).add
    ((((hasDerivAt_id' t).mul hh).const_mul (b*d*n)).mul_const D⁻¹)
  refine H.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · apply Filter.Eventually.of_forall
    intro x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    rw [show env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) = T x from hangle x]
    rw [show (FieldInterpretation.complex.withHeadInterpretation E).fn .sinh (T x) = Complex.sinh (T x) from rfl,
      show (FieldInterpretation.complex.withHeadInterpretation E).fn .cosh (T x) = Complex.cosh (T x) from rfl]
    dsimp only [b, d, n, D]
    ring
  · change _ = Complex.sinh (d * (env "a" + b * I.ln (env "c" * P.pow t n)))
    rw [hangle]
    generalize Complex.sinh (T t) = S, Complex.cosh (T t) = C
    dsimp only [D] at hden ⊢
    field_simp [ht, hden]
    ring

/-- Integral `b*d` cancels the logarithm jump; `n = 0` makes the logarithm constant. -/
def rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder : CalculusRule :=
  { rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts with
    id := "integration.rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder"
    offCutComplex := []
    conditions := integralLogHyperbolicOrder :: rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions }

noncomputable def rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  intro env hc t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hp2 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 2 = x ^ 2 := Complex.cpow_two x
  have hc' : ((∃ j : ℤ, env "b" * env "d" = j) ∨ env "n" = 0) ∧ (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -1) ≠ 0 := by
    simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hp2,rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, integralLogHyperbolicOrder,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, L.pow.pow_int]
      at hc
    exact ⟨hc.1, hc.2.2⟩
  simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_neg_one, L.pow.pow_int] at hF ⊢
  simp only [hp2]
  let b := env "b"
  let d := env "d"
  let n := env "n"
  let D := b ^ 2 * d ^ 2 * n ^ 2 + -1
  have hn := hF.1.1
  have hl := hF.1.2
  have hden : D ≠ 0 := hc'.2
  refine ⟨⟨⟨⟨⟨hn, hl⟩, .of_forall fun _ => L.cosh_defined _⟩, Or.inl hden⟩,
    ⟨⟨hn, hl⟩, .of_forall fun _ => L.sinh_defined _⟩, Or.inl hden⟩, ?_⟩
  have ht := L.pow.ne_zero _ _ hn.self_of_nhds
  have hu : env "c" * t ^ n ≠ 0 := hl.self_of_nhds
  have ⟨hs, hh⟩ := log_coordinate_hyperbolic_derivatives_of_int_or_constant (A := d * env "a") hc'.1 hn.self_of_nhds hu
  let T (x : ℂ) := d * env "a" + b * d * Complex.log (env "c" * x ^ n)
  change HasDerivAt (fun v => Complex.sinh (T v)) (b * d * n * t⁻¹ * Complex.cosh (T t)) t at hs
  change HasDerivAt (fun v => Complex.cosh (T v)) (b * d * n * t⁻¹ * Complex.sinh (T t)) t at hh
  have hangle (y : ℂ) : d * (env "a" + b * I.ln (env "c" * P.pow y n)) = T y := by
    change d * (env "a" + b * Complex.log (env "c" * y ^ n)) = _
    dsimp only [T]
    ring
  have H := ((((hasDerivAt_id' t).mul hh).neg).mul_const D⁻¹).add
    ((((hasDerivAt_id' t).mul hs).const_mul (b*d*n)).mul_const D⁻¹)
  refine H.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · apply Filter.Eventually.of_forall
    intro x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    rw [show env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) = T x from hangle x]
    rw [show (FieldInterpretation.complex.withHeadInterpretation E).fn .sinh (T x) = Complex.sinh (T x) from rfl,
      show (FieldInterpretation.complex.withHeadInterpretation E).fn .cosh (T x) = Complex.cosh (T x) from rfl]
    dsimp only [b, d, n, D]
    ring
  · change _ = Complex.cosh (d * (env "a" + b * I.ln (env "c" * P.pow t n)))
    rw [hangle]
    generalize Complex.sinh (T t) = S, Complex.cosh (T t) = C
    dsimp only [D] at hden ⊢
    field_simp [ht, hden]
    ring

/-- Integral `b*d` cancels the logarithm jump; `n = 0` makes the logarithm constant. -/
def rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder : CalculusRule :=
  { rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm with
    id := "integration.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder"
    offCutComplex := []
    conditions := integralLogHyperbolicOrder :: rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.conditions.take 2 }

noncomputable def rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  intro env hc t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hp2 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 2 = x ^ 2 := Complex.cpow_two x
  have hc' : ((∃ j : ℤ, env "b" * env "d" = j) ∨ env "n" = 0) ∧ (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -(env "m" + 1) ^ 2) ≠ 0 ∧ env "e" ≠ 0 := by
    simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hp2,rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm, integralLogHyperbolicOrder,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, L.pow.pow_int]
      at hc
    exact ⟨hc.1, hc.2.1.2, hc.2.2⟩
  simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_neg_one, L.pow.pow_int] at hF ⊢
  simp only [hp2]
  let b := env "b"
  let d := env "d"
  let n := env "n"
  let D := b ^ 2 * d ^ 2 * n ^ 2 + -(env "m" + 1) ^ 2
  let e := env "e"
  let m := env "m"
  have hD : b ^ 2 * d ^ 2 * e * n ^ 2 + -(e * (m + 1) ^ 2) = e * D := by dsimp [D]; ring
  rw [hD]
  have hn := hF.2.1.1
  have hl := hF.2.1.2
  have hw' := hF.1.mono fun x hx => L.pow.defined_add_one hx
  have hD0 : D ≠ 0 := hc'.2.1
  have he0 : e ≠ 0 := hc'.2.2
  have hden : e * D ≠ 0 := mul_ne_zero he0 hD0
  refine ⟨⟨⟨⟨hw', ⟨⟨hn, hl⟩, .of_forall fun _ => L.sinh_defined _⟩⟩, Or.inl hden⟩,
    ⟨hw', ⟨⟨hn, hl⟩, .of_forall fun _ => L.cosh_defined _⟩⟩, Or.inl hden⟩, ?_⟩
  have ht := L.pow.ne_zero _ _ hn.self_of_nhds
  have hu : env "c" * t ^ n ≠ 0 := hl.self_of_nhds
  have ⟨hs, hh⟩ := log_coordinate_hyperbolic_derivatives_of_int_or_constant (A := d * env "a") hc'.1 hn.self_of_nhds hu
  let T (x : ℂ) := d * env "a" + b * d * Complex.log (env "c" * x ^ n)
  change HasDerivAt (fun v => Complex.sinh (T v)) (b * d * n * t⁻¹ * Complex.cosh (T t)) t at hs
  change HasDerivAt (fun v => Complex.cosh (T v)) (b * d * n * t⁻¹ * Complex.sinh (T t)) t at hh
  have hangle (y : ℂ) : d * (env "a" + b * I.ln (env "c" * P.pow y n)) = T y := by
    change d * (env "a" + b * Complex.log (env "c" * y ^ n)) = _
    dsimp only [T]
    ring
  have hTx : HasDerivAt (fun x : ℂ => P.pow (e*x) (m+1))
      ((m+1) * P.pow (e*t) m * e) t := by
    have H := (L.pow.deriv _ _ hw'.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul e)
    change HasDerivAt (fun x : ℂ => P.pow (e*x) (m+1)) ((m+1) * P.pow (e*t) (m+1-1) * (e*1)) t at H
    simpa only [add_sub_cancel_right, mul_one] using H
  have hwp : P.pow (e*t) (m+1) = P.pow (e*t) m * (e*t) := by
    simpa only [Int.cast_one, zpow_one] using L.pow.pow_add_int (e*t) m 1 (L.pow.ne_zero _ _ hF.1.self_of_nhds)
  have H := (((hTx.mul hs).const_mul (-1 + -m)).mul_const (e * D)⁻¹).add
    (((hTx.mul hh).const_mul (b*d*n)).mul_const (e * D)⁻¹)
  refine H.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · apply Filter.Eventually.of_forall
    intro x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    rw [show env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) = T x from hangle x]
    rw [show (FieldInterpretation.complex.withHeadInterpretation E).fn .sinh (T x) = Complex.sinh (T x) from rfl,
      show (FieldInterpretation.complex.withHeadInterpretation E).fn .cosh (T x) = Complex.cosh (T x) from rfl]
    dsimp only [b, d, n, e, m, P]
    ring
  · rw [hwp]
    change _ = P.pow (e*t) m * Complex.sinh (d * (env "a" + b * I.ln (env "c" * P.pow t n)))
    rw [hangle]
    generalize Complex.sinh (T t) = S, Complex.cosh (T t) = C
    field_simp [ht, hden, he0, hD0]
    dsimp only [D]
    ring

/-- Integral `b*d` cancels the logarithm jump; `n = 0` makes the logarithm constant. -/
def rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder : CalculusRule :=
  { rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm with
    id := "integration.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder"
    offCutComplex := []
    conditions := integralLogHyperbolicOrder :: rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.conditions.take 2 }

noncomputable def rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  intro env hc t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hp2 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 2 = x ^ 2 := Complex.cpow_two x
  have hc' : ((∃ j : ℤ, env "b" * env "d" = j) ∨ env "n" = 0) ∧ (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + -(env "m" + 1) ^ 2) ≠ 0 ∧ env "e" ≠ 0 := by
    simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hp2,rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm, integralLogHyperbolicOrder,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, L.pow.pow_int]
      at hc
    exact ⟨hc.1, hc.2.1.2, hc.2.2⟩
  simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_neg_one, L.pow.pow_int] at hF ⊢
  simp only [hp2]
  let b := env "b"
  let d := env "d"
  let n := env "n"
  let D := b ^ 2 * d ^ 2 * n ^ 2 + -(env "m" + 1) ^ 2
  let e := env "e"
  let m := env "m"
  have hD : b ^ 2 * d ^ 2 * e * n ^ 2 + -(e * (m + 1) ^ 2) = e * D := by dsimp [D]; ring
  rw [hD]
  have hn := hF.2.1.1
  have hl := hF.2.1.2
  have hw' := hF.1.mono fun x hx => L.pow.defined_add_one hx
  have hD0 : D ≠ 0 := hc'.2.1
  have he0 : e ≠ 0 := hc'.2.2
  have hden : e * D ≠ 0 := mul_ne_zero he0 hD0
  refine ⟨⟨⟨⟨hw', ⟨⟨hn, hl⟩, .of_forall fun _ => L.cosh_defined _⟩⟩, Or.inl hden⟩,
    ⟨hw', ⟨⟨hn, hl⟩, .of_forall fun _ => L.sinh_defined _⟩⟩, Or.inl hden⟩, ?_⟩
  have ht := L.pow.ne_zero _ _ hn.self_of_nhds
  have hu : env "c" * t ^ n ≠ 0 := hl.self_of_nhds
  have ⟨hs, hh⟩ := log_coordinate_hyperbolic_derivatives_of_int_or_constant (A := d * env "a") hc'.1 hn.self_of_nhds hu
  let T (x : ℂ) := d * env "a" + b * d * Complex.log (env "c" * x ^ n)
  change HasDerivAt (fun v => Complex.sinh (T v)) (b * d * n * t⁻¹ * Complex.cosh (T t)) t at hs
  change HasDerivAt (fun v => Complex.cosh (T v)) (b * d * n * t⁻¹ * Complex.sinh (T t)) t at hh
  have hangle (y : ℂ) : d * (env "a" + b * I.ln (env "c" * P.pow y n)) = T y := by
    change d * (env "a" + b * Complex.log (env "c" * y ^ n)) = _
    dsimp only [T]
    ring
  have hTx : HasDerivAt (fun x : ℂ => P.pow (e*x) (m+1))
      ((m+1) * P.pow (e*t) m * e) t := by
    have H := (L.pow.deriv _ _ hw'.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul e)
    change HasDerivAt (fun x : ℂ => P.pow (e*x) (m+1)) ((m+1) * P.pow (e*t) (m+1-1) * (e*1)) t at H
    simpa only [add_sub_cancel_right, mul_one] using H
  have hwp : P.pow (e*t) (m+1) = P.pow (e*t) m * (e*t) := by
    simpa only [Int.cast_one, zpow_one] using L.pow.pow_add_int (e*t) m 1 (L.pow.ne_zero _ _ hF.1.self_of_nhds)
  have H := (((hTx.mul hh).const_mul (-1 + -m)).mul_const (e * D)⁻¹).add
    (((hTx.mul hs).const_mul (b*d*n)).mul_const (e * D)⁻¹)
  refine H.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · apply Filter.Eventually.of_forall
    intro x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    rw [show env "d" * (env "a" + env "b" * I.ln (env "c" * P.pow x (env "n"))) = T x from hangle x]
    rw [show (FieldInterpretation.complex.withHeadInterpretation E).fn .sinh (T x) = Complex.sinh (T x) from rfl,
      show (FieldInterpretation.complex.withHeadInterpretation E).fn .cosh (T x) = Complex.cosh (T x) from rfl]
    dsimp only [b, d, n, e, m, P]
    ring
  · rw [hwp]
    change _ = P.pow (e*t) m * Complex.cosh (d * (env "a" + b * I.ln (env "c" * P.pow t n)))
    rw [hangle]
    generalize Complex.sinh (T t) = S, Complex.cosh (T t) = C
    field_simp [ht, hden, he0, hD0]
    dsimp only [D]
    ring

noncomputable def integralLogHyperbolicSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "b" || s = "n" then 2 else 1

private theorem integral_log_sample_near : ∀ᶠ z : ℂ in 𝓝 1, z ≠ 0 :=
  continuousAt_id.eventually_ne one_ne_zero

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder_instance :
    IntegralCutPointInstance rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.offCutComplex.head! integralLogHyperbolicSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · filter_upwards [integral_log_sample_near] with x hx
    simp only [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts]
    integral_cut_point_values [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm]
    norm_num [integralLogHyperbolicSample, hx, Complex.cpow_natCast, intValue?_eq_some_iff]
    exact Or.inr ⟨2, by norm_num⟩
  all_goals simp only [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts, integralLogHyperbolicOrder]
  all_goals integral_cut_point_values [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm]
  all_goals norm_num [integralLogHyperbolicSample, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder_instance :
    IntegralCutPointInstance rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.offCutComplex.head! integralLogHyperbolicSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · filter_upwards [integral_log_sample_near] with x hx
    simp only [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts]
    integral_cut_point_values [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm]
    norm_num [integralLogHyperbolicSample, hx, Complex.cpow_natCast, intValue?_eq_some_iff]
    exact Or.inr ⟨2, by norm_num⟩
  all_goals simp only [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts, integralLogHyperbolicOrder]
  all_goals integral_cut_point_values [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm]
  all_goals norm_num [integralLogHyperbolicSample, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder_instance :
    IntegralCutPointInstance rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.offCutComplex.head! integralLogHyperbolicSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · filter_upwards [integral_log_sample_near] with x hx
    simp only [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm]
    integral_cut_point_values [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm]
    norm_num [integralLogHyperbolicSample, hx, Complex.cpow_natCast, intValue?_eq_some_iff]
    exact ⟨Or.inr ⟨1, Int.cast_one.symm⟩, Or.inr ⟨2, by norm_num⟩⟩
  all_goals simp only [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm, integralLogHyperbolicOrder]
  all_goals integral_cut_point_values [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm]
  all_goals norm_num [integralLogHyperbolicSample, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder_instance :
    IntegralCutPointInstance rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.offCutComplex.head! integralLogHyperbolicSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · filter_upwards [integral_log_sample_near] with x hx
    simp only [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm]
    integral_cut_point_values [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm]
    norm_num [integralLogHyperbolicSample, hx, Complex.cpow_natCast, intValue?_eq_some_iff]
    exact ⟨Or.inr ⟨1, Int.cast_one.symm⟩, Or.inr ⟨2, by norm_num⟩⟩
  all_goals simp only [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm, integralLogHyperbolicOrder]
  all_goals integral_cut_point_values [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormIntegralLogOrder, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm]
  all_goals norm_num [integralLogHyperbolicSample, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

end OSR.Rubi
