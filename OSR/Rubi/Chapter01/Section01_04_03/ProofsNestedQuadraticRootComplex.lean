module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsNestedQuadraticRootReal -- shake: keep (also exports the real proofs)
import OSR.FractionalPower.HalfPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NestedQuadraticRootsComplex
public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section
noncomputable section

/-! # The printed complex primitive of §1.4.3 #29

The complex source cannot meet either root zero in an open neighborhood, so
the original quotients by those roots need no additional condition. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "original" => rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm
local notation "copyRule" => rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03

private theorem nested_complex_conditions (useCopy : Bool) (v : String → ℂ) :
    (∀ c ∈ (if useCopy then copyRule else original).conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ↔
      v "a" ^ 2 = v "b" ^ 2 * v "c" ∧ v "a" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ v "d" ≠ 0 := by
  cases useCopy <;> simp [rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm,
    rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat,
    intValue_complex_two, sub_eq_zero, ← sub_eq_add_neg, mul_assoc, and_assoc]
  exact fun _ ha hb hc hd => ⟨ha, hb, hc, hd⟩

private theorem nested_body_complex (v : String → ℂ) (x : ℂ) :
    let Q := v "c" + v "d" * x ^ 2
    let U := v "a" + v "b" * nestedComplexS (v "c") (v "d") x
    (DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body ↔
      (Q ∈ Complex.slitPlane ∨ Q = 0) ∧ (U ∈ Complex.slitPlane ∨ U = 0)) ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body =
      nestedComplexR (v "a") (v "b") (v "c") (v "d") x := by
  norm_num [rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Complex.cpow_ofNat, intValue_complex_two]

private theorem nested_complex_result (v : String → ℂ) (x : ℂ)
    (he : v "a" ^ 2 = v "b" ^ 2 * v "c")
    (hP : v "c" + v "d" * x ^ 2 ∈ Complex.slitPlane)
    (hU : v "a" + v "b" * nestedComplexS (v "c") (v "d") x ∈ Complex.slitPlane) :
    let R := nestedComplexR (v "a") (v "b") (v "c") (v "d") x
    DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).result ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).result =
      (2 / 3) * (x * R + v "a" * (x / R)) := by
  let S := nestedComplexS (v "c") (v "d") x
  let R := nestedComplexR (v "a") (v "b") (v "c") (v "d") x
  have hr : R ≠ 0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hU)
  have hS : S ^ 2 = v "c" + v "d" * x ^ 2 := Registry.complex_sqrt_sq _
  have hR : R ^ 2 = v "a" + v "b" * S := Registry.complex_sqrt_sq _
  have cp : (v "a" + v "b" * S) ^ ((3 : ℂ) / 2) = R ^ 3 := by
    rw [div_eq_mul_inv]
    exact HalfIntegerPowerLaws.complex.pow_three (v "a" + v "b" * S)
  have h3 : (3 : ℂ) * R ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  have hU0 := Complex.slitPlane_ne_zero hU
  have hi : ∃ k : ℤ, (-1 : ℂ) = k := ⟨-1, by simp⟩
  have h' := nested_quadratic_printed_eq he hS hR hr
  simp only [S, R] at cp h3 hr hU0 h' ⊢
  constructor
  · norm_num [rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue_complex_two,
      intValue_neg_one, intValue_two, intValue_three, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one,
      hP, hU, cp, h3, hr, hi, hU0]
  · norm_num [rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat, Complex.cpow_neg,
      Complex.cpow_one, cp] at h' ⊢
    simpa only [div_eq_mul_inv, mul_inv_rev, one_mul] using h'

private theorem nested_holds_complex (useCopy : Bool) :
    (if useCopy then copyRule else original).HoldsOffAllCuts .complex := by
  let r := if useCopy then copyRule else original
  suffices AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x" r.conditions (copyRule).body (copyRule).result by
    cases useCopy <;> exact this
  intro v hc t ht
  obtain ⟨he, _, hb, _, hd⟩ := (nested_complex_conditions useCopy v).mp hc
  have hn := ht.mono fun x hx => (nested_body_complex v x).1.mp hx
  have hP := (eventually_eventually_nhds.2 (hn.mono fun _ hx => hx.1)).mono fun _ hx => nested_complex_inner_slit hd hx
  have hU := ((eventually_eventually_nhds.2 hP).and (eventually_eventually_nhds.2 (hn.mono fun _ hx => hx.2))).mono
    fun _ hx => nested_complex_outer_slit hb hd hx.1 hx.2
  have hdata := (hP.and hU).mono fun x hx => nested_complex_result v x he hx.1 hx.2
  refine ⟨hdata.mono fun _ hx => hx.1, ?_⟩
  rw [(nested_body_complex v t).2]
  have hS := hP.self_of_nhds
  have hR := hU.self_of_nhds
  refine (hasDerivAt_nested_quadratic_root_ratio (x := t) (S := nestedComplexS (v "c") (v "d"))
    (R := nestedComplexR (v "a") (v "b") (v "c") (v "d")) he (Registry.complex_sqrt_sq _) (Registry.complex_sqrt_sq _)
    ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hS))
    ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hR))
    (hasDerivAt_nestedComplexR hS hR)).congr_of_eventuallyEq (hdata.mono fun _ hx => hx.2)

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm_holds_complex :
    (original).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| nested_holds_complex false

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03_holds_complex :
    (copyRule).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| nested_holds_complex true

private theorem nested_complex_applies (useCopy : Bool) :
    let r := if useCopy then copyRule else original
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body := by
  refine ⟨fun _ => 1, 0, (nested_complex_conditions useCopy _).mpr (by norm_num), ?_⟩
  have hP : (1 : ℂ) + 1 * (0 : ℂ) ^ 2 ∈ Complex.slitPlane := .inl (by norm_num)
  have hU : (1 : ℂ) + 1 * nestedComplexS 1 1 0 ∈ Complex.slitPlane := by
    apply Or.inl
    norm_num [nestedComplexS, complex_sqrt_one]
  have hp := (hasDerivAt_const_add_mul_square (1 : ℂ) 1 0).continuousAt (Complex.isOpen_slitPlane.mem_nhds hP)
  have hu := (((hasDerivAt_nestedComplexS hP).const_mul 1).const_add 1).continuousAt
    (Complex.isOpen_slitPlane.mem_nhds hU)
  filter_upwards [hp, hu] with x hx hx'
  have hh := (nested_body_complex (fun _ => 1) x).1.mpr ⟨.inl hx, .inl hx'⟩
  cases useCopy <;> exact hh

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm_applies_complex :
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ (original).conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (original).body :=
  nested_complex_applies false

theorem rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03_applies_complex :
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ (copyRule).conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body :=
  nested_complex_applies true

end OSR.Rubi
