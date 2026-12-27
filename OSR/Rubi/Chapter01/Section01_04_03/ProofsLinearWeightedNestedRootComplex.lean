module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsLinearWeightedNestedRoot
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearWeightedNestedRoot
import OSR.Toolkit.NestedQuadraticRootsComplex
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Complex closed forms for the linear-weighted nested root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "original" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm
local notation "copyRule" => rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03

private abbrev linV (v : String → ℂ) (x : ℂ) := v "f" * ComplexFunctions.sqrt (linQ v x)
private abbrev linU (v : String → ℂ) (x : ℂ) := v "d" + v "e" * x + linV v x
private abbrev linR (v : String → ℂ) (x : ℂ) := ComplexFunctions.sqrt (linU v x)

private theorem lin_read_complex (v : String → ℂ) (x : ℂ) :
    (DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body ↔
      (linQ v x ∈ Complex.slitPlane ∨ linQ v x = 0) ∧ (linU v x ∈ Complex.slitPlane ∨ linU v x = 0)) ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body =
      (v "g" + v "h" * x) * linR v x := by
  norm_num [rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Complex.cpow_ofNat, intValue_complex_two, linQ, linU, linV, linR]

private theorem lin_ordinary_read_complex (v : String → ℂ) (x : ℂ) (hh : v "h" ≠ 0)
    (hB : linB v ≠ 0) (hQ : linQ v x ∈ Complex.slitPlane) (hU : linU v x ∈ Complex.slitPlane) :
    DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearResult ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearResult =
      v "h" * linearWeightedNestedPrimitive (linA v) (v "e") (linB v) (linZ v x) (linR v x) := by
  have hr := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hU)
  simp only [linQ, linU, linV] at hQ hU hr
  unfold linB at hB
  norm_num [nestedLinearResult, linAExpr, linBExpr, linR, linU, linV, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linA, linB, linZ, linQ, hh,
    hQ, hU, hr, hB, linearWeightedNestedPrimitive, centeredW, centeredY, ← sub_eq_add_neg, mul_assoc]

private theorem lin_hasDerivAt_q (v : String → ℂ) (x : ℂ) :
    HasDerivAt (linQ v) (v "b" + 2 * v "c" * x) x := by
  unfold linQ
  convert (((hasDerivAt_id x).const_mul (v "b")).const_add (v "a")).add
    (((hasDerivAt_id x).pow 2).const_mul (v "c")) using 1
  · funext z; simp
  · simp; ring

private theorem lin_q_slit {v : String → ℂ} {t : ℂ} (hc : v "c" ≠ 0)
    (hn : ∀ᶠ x in 𝓝 t, linQ v x ∈ Complex.slitPlane ∨ linQ v x = 0) :
    linQ v t ∈ Complex.slitPlane := by
  refine slitPlane_of_eventually_slitPlane_or_zero
    (.of_forall fun x => (lin_hasDerivAt_q v x).differentiableAt) (fun h => ?_) hn
  have hz : ∀ᶠ x in 𝓝 t, v "b" + 2 * v "c" * x = 0 := (eventually_eventually_nhds.2 h).mono
    fun x hx => (lin_hasDerivAt_q v x).unique ((hasDerivAt_const x (linQ v t)).congr_of_eventuallyEq hx)
  have hd := (((hasDerivAt_id t).const_mul (2 * v "c")).const_add (v "b"))
  have he := hd.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)
  exact (mul_ne_zero two_ne_zero hc) (by simpa using he)

private theorem lin_deriv_v {v : String → ℂ} {x : ℂ} (hf : v "f" ≠ 0)
    (hq : linQ v x ∈ Complex.slitPlane) :
    HasDerivAt (linV v) (v "f" ^ 2 * (v "b" + 2 * v "c" * x) / (2 * linV v x)) x := by
  have hS := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hq)
  have hd := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl hq⟩ hS).2
  refine ((hd.comp x (lin_hasDerivAt_q v x)).const_mul (v "f")).congr_deriv ?_
  change v "f" * ((2 * ComplexFunctions.sqrt (linQ v x))⁻¹ * (v "b" + 2 * v "c" * x)) = _
  unfold linV
  field_simp

private theorem lin_u_slit {v : String → ℂ} {t : ℂ} (hf : v "f" ≠ 0)
    (hd : linB v ≠ v "e" ^ 2)
    (hsq : ∀ x, linV v x ^ 2 = linA v ^ 2 + 2 * linA v * v "e" * linZ v x + linB v * linZ v x ^ 2)
    (hQ : ∀ᶠ x in 𝓝 t, linQ v x ∈ Complex.slitPlane)
    (hU : ∀ᶠ x in 𝓝 t, linU v x ∈ Complex.slitPlane ∨ linU v x = 0) :
    linU v t ∈ Complex.slitPlane := by
  have hL : ∀ x : ℂ, v "d" + v "e" * x = linA v + v "e" * linZ v x := by
    intro x; unfold linA linZ; ring
  by_contra H
  have h0 : linU v t = 0 := hU.self_of_nhds.resolve_left H
  have hloc : ∀ᶠ x in 𝓝 t, linU v x = linU v t := by
    by_contra hn
    apply H
    refine slitPlane_of_eventually_slitPlane_or_zero (hQ.mono fun x hx => ?_) hn hU
    have hD := (((hasDerivAt_id x).const_mul (v "e")).const_add (v "d")).add (lin_deriv_v hf hx)
    exact hD.differentiableAt
  have hz : ∀ᶠ x in 𝓝 t, linZ v x = 0 := hloc.mono fun x hx => by
    rw [h0] at hx
    have hV : linV v x = -(linA v + v "e" * linZ v x) := by
      change v "d" + v "e" * x + linV v x = 0 at hx
      rw [hL] at hx
      linear_combination hx
    have he := hsq x
    rw [hV, neg_sq] at he
    have he' : (linB v - v "e" ^ 2) * linZ v x ^ 2 = 0 := by linear_combination -he
    exact not_imp_not.mp (pow_ne_zero 2) ((mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hd))
  have he := ((hasDerivAt_id t).add_const (v "g" / v "h")).unique
    ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)
  exact one_ne_zero he

private theorem lin_complex_conds (useCopy : Bool) (v : String → ℂ) :
    (∀ c ∈ (nestedLinearOrdinary (if useCopy then copyRule else original)).conditions,
      ConditionHoldsWithPowers .complex PowerExtension.complex v c) ↔
      (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
        (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2) ∧
      2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
        (2 * v "c" * v "g" - v "b" * v "h") ∧
      v "h" ≠ 0 ∧ v "e" ≠ 0 ∧ v "f" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ linB v ≠ v "e" ^ 2 := by
  have h2 (u : ℂ) : ∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → u ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  cases useCopy <;> simp [nestedLinearOrdinary, linBExpr,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linB,
    sub_zero, sub_eq_zero, ← sub_eq_add_neg, h2]
  all_goals
    have he : 2 * v "e" ^ 2 * v "g" - 2 * v "d" * v "e" * v "h" =
        2 * v "e" * (v "e" * v "g" - v "d" * v "h") := by ring
    rw [he]
    tauto

private theorem lin_complex_square_conds (useCopy : Bool) (v : String → ℂ) :
    (∀ c ∈ (nestedLinearSquare (if useCopy then copyRule else original)).conditions,
      ConditionHoldsWithPowers .complex PowerExtension.complex v c) ↔
      (v "e" * v "g" - v "d" * v "h") ^ 2 = v "f" ^ 2 *
        (v "c" * v "g" ^ 2 - v "b" * v "g" * v "h" + v "a" * v "h" ^ 2) ∧
      2 * v "e" * (v "e" * v "g" - v "d" * v "h") = v "f" ^ 2 *
        (2 * v "c" * v "g" - v "b" * v "h") ∧
      v "h" ≠ 0 ∧ v "e" ≠ 0 ∧ v "f" ≠ 0 ∧ v "b" ≠ 0 ∧ v "c" ≠ 0 ∧ linB v = v "e" ^ 2 := by
  have h2 (u : ℂ) : ∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → u ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  cases useCopy <;> simp [nestedLinearSquare, linBExpr,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm,
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linB,
    sub_zero, sub_eq_zero, ← sub_eq_add_neg, h2]
  all_goals
    have he : 2 * v "e" ^ 2 * v "g" - 2 * v "d" * v "e" * v "h" =
        2 * v "e" * (v "e" * v "g" - v "d" * v "h") := by ring
    rw [he]
    tauto

private theorem lin_ordinary_holds_complex (useCopy : Bool) :
    (nestedLinearOrdinary (if useCopy then copyRule else original)).HoldsOffAllCuts .complex := by
  suffices AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x"
      (nestedLinearOrdinary (if useCopy then copyRule else original)).conditions (copyRule).body nestedLinearResult by
    cases useCopy <;> exact this
  intro v hc t ht
  obtain ⟨hm, hm', hh, _, hf, _, hc, hd⟩ := (lin_complex_conds useCopy v).mp hc
  have hB : linB v ≠ 0 := mul_ne_zero (pow_ne_zero _ hf) hc
  have hs (x : ℂ) : linV v x ^ 2 = linA v ^ 2 + 2 * linA v * v "e" * linZ v x + linB v * linZ v x ^ 2 := by
    rw [show linV v x ^ 2 = v "f" ^ 2 * linQ v x by
      unfold linV; rw [mul_pow, Registry.complex_sqrt_sq]]
    exact lin_square hh hm hm' x
  have hsource := ht.mono fun x hx => (lin_read_complex v x).1.mp hx
  have hQ := (eventually_eventually_nhds.2 (hsource.mono fun _ hx => hx.1)).mono fun _ hx => lin_q_slit hc hx
  have hU := ((eventually_eventually_nhds.2 hQ).and (eventually_eventually_nhds.2 (hsource.mono fun _ hx => hx.2))).mono
    fun _ hx => lin_u_slit hf hd hs hx.1 hx.2
  have hread := (hQ.and hU).mono fun x hx => lin_ordinary_read_complex v x hh hB hx.1 hx.2
  refine ⟨hread.mono fun _ hx => hx.1, ?_⟩
  have hdV := lin_deriv_v hf hQ.self_of_nhds
  have hv' : v "f" ^ 2 * (v "b" + 2 * v "c" * t) / (2 * linV v t) =
      (linA v * v "e" + linB v * linZ v t) / linV v t := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hf
      ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds))))
      (mul_ne_zero hf ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds)))]
    apply mul_right_cancel₀ (mul_ne_zero hf ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds)))
    unfold linA linB linZ
    field_simp
    linear_combination ComplexFunctions.sqrt (linQ v t) ^ 2 * hm'
  rw [hv'] at hdV
  have hU' := (((hasDerivAt_id t).const_mul (v "e")).const_add (v "d")).add hdV
  have hNz := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hU.self_of_nhds)
  have hroot := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl hU.self_of_nhds⟩ hNz).2
  let R := fun z => linR v (z - v "g" / v "h")
  have htrans : linZ v t - v "g" / v "h" = t := add_sub_cancel_right ..
  have hre : R (linZ v t) = linR v t := congrArg (linR v) htrans
  have hr0 : R (linZ v t) ^ 2 = linA v + v "e" * linZ v t + linV v t := by
    rw [hre]
    change ComplexFunctions.sqrt (linU v t) ^ 2 = _
    rw [Registry.complex_sqrt_sq]
    unfold linU linA linZ
    ring
  have hr' : HasDerivAt R ((v "e" + (linA v * v "e" + linB v * linZ v t) / linV v t) / (2 * R (linZ v t))) (linZ v t) := by
    rw [hre]
    have hh' := (hasDerivAt_id (linZ v t)).sub_const (v "g" / v "h")
    have hroot' := hroot.comp t hU'
    rw [← htrans] at hroot'
    refine (hroot'.comp (linZ v t) hh').congr_deriv ?_
    rw [htrans]

    change (2 * linR v t)⁻¹ * (v "e" * 1 + _) * 1 = _
    simp only [mul_one, div_eq_mul_inv, mul_comm ((2 * linR v t)⁻¹)]
  have hVV : linV v t ≠ 0 := mul_ne_zero hf ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ.self_of_nhds))
  have hF := hasDerivAt_linearWeightedNestedPrimitive hB hVV (hre ▸ hNz) (hs t) hr0 hr'
  have hF' := (hF.comp t ((hasDerivAt_id t).add_const (v "g" / v "h"))).const_mul (v "h")
  rw [(lin_read_complex v t).2]
  refine (hF'.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [hre, mul_one]
    unfold linZ
    field_simp
    ring
  · filter_upwards [hread] with x hx
    change _ = v "h" * linearWeightedNestedPrimitive (linA v) (v "e") (linB v) (linZ v x) (R (linZ v x))
    rw [show R (linZ v x) = linR v x by unfold R linZ; rw [add_sub_cancel_right]]
    exact hx.2

private theorem lin_square_read_complex (v : String → ℂ) (x : ℂ) (hh : v "h" ≠ 0) (he : v "e" ≠ 0)
    (hQ : linQ v x ∈ Complex.slitPlane ∨ linQ v x = 0)
    (hU : linU v x ∈ Complex.slitPlane ∨ linU v x = 0) :
    DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearSquareResult ∧
    evalWithPowers .complex PowerExtension.complex (Function.update v "x" x) nestedLinearSquareResult =
      v "h" * linearWeightedSquarePrimitive (linA v) (v "e") (linR v x) := by
  simp only [linQ, linU, linV] at hQ hU
  norm_num [nestedLinearSquareResult, linAExpr, linR, linU, linV, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, linA, linQ,
    hh, he, hQ, hU, linearWeightedSquarePrimitive, ← sub_eq_add_neg, mul_assoc]

private theorem lin_square_holds_complex (useCopy : Bool) :
    (nestedLinearSquare (if useCopy then copyRule else original)).HoldsOffAllCuts .complex := by
  suffices AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x"
      (nestedLinearSquare (if useCopy then copyRule else original)).conditions (copyRule).body nestedLinearSquareResult by
    cases useCopy <;> exact this
  intro v hc t ht
  obtain ⟨hm, hm', hh, he, hf, _, hc, hd⟩ := (lin_complex_square_conds useCopy v).mp hc
  have hL (x : ℂ) : v "d" + v "e" * x = linA v + v "e" * linZ v x := by
    unfold linA linZ
    ring
  have hs (x : ℂ) : linV v x ^ 2 = (v "d" + v "e" * x) ^ 2 := by
    rw [hL, show linV v x ^ 2 = v "f" ^ 2 * linQ v x by unfold linV; rw [mul_pow, Registry.complex_sqrt_sq],
      lin_square hh hm hm' x, hd]
    ring
  have hsource := ht.mono fun x hx => (lin_read_complex v x).1.mp hx
  have hQ := (eventually_eventually_nhds.2 (hsource.mono fun _ hx => hx.1)).mono fun _ hx => lin_q_slit hc hx
  have hread := hsource.mono fun x hx => lin_square_read_complex v x hh he hx.1 hx.2
  have hUn : ∀ᶠ x in 𝓝 t, linU v x ∈ Complex.slitPlane ∨ linU v x = 0 := hsource.mono fun _ hx => hx.2
  refine ⟨hread.mono fun _ hx => hx.1, ?_⟩
  by_cases htU : linU v t = 0
  · have hU : ∀ᶠ x in 𝓝 t, linU v x = linU v t := by
      by_contra hnot
      refine Complex.slitPlane_ne_zero (slitPlane_of_eventually_slitPlane_or_zero ?_ hnot hUn) htU
      exact hQ.mono fun x hx => ((((hasDerivAt_id x).const_mul (v "e")).const_add (v "d")).add
        (lin_deriv_v hf hx)).differentiableAt
    have hR : ∀ᶠ x in 𝓝 t, linR v x = 0 := hU.mono fun x hx => (complex_sqrt_eq_zero _).2 (hx.trans htU)
    have K : (v "g" + v "h" * t) * linR v t = 0 := by rw [hR.self_of_nhds, mul_zero]
    rw [(lin_read_complex v t).2, K]
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hread, hR] with x hx hr
    rw [hx.2, hr]
    simp [linearWeightedSquarePrimitive]
  · have htS := hUn.self_of_nhds.resolve_right htU
    have hUD := (((hasDerivAt_id t).const_mul (v "e")).const_add (v "d")).add (lin_deriv_v hf hQ.self_of_nhds)
    have hV : linV v =ᶠ[𝓝 t] fun x => v "d" + v "e" * x := by
      filter_upwards [hUD.continuousAt.eventually_ne htU] with x hx
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 (hs x)).resolve_right fun h => hx ?_
      change v "d" + v "e" * x + linV v x = 0
      rw [h, add_neg_cancel]
    have hE : HasDerivAt (linU v) (2 * v "e") t := by
      have hD := (((hasDerivAt_id t).const_mul (v "e")).const_add (v "d")).const_mul 2
      refine (hD.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      exact hV.mono fun x hx => by change _ + linV v x = _; rw [hx]; simp only [id_eq]; ring
    have hR0 : linR v t ≠ 0 := (complex_sqrt_eq_zero _).not.mpr htU
    have hR := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl htS⟩ hR0).2
    have hR' : HasDerivAt (linR v) (v "e" / linR v t) t := by
      refine (hR.comp t hE).congr_deriv ?_
      change (2 * linR v t)⁻¹ * (2 * v "e") = _
      field_simp
    have hR2 : linR v t ^ 2 = 2 * (linA v + v "e" * linZ v t) := by
      change ComplexFunctions.sqrt (linU v t) ^ 2 = _
      rw [Registry.complex_sqrt_sq]
      change v "d" + v "e" * t + linV v t = _
      have hVt : linV v t = v "d" + v "e" * t := hV.self_of_nhds
      rw [hVt]
      linear_combination 2 * hL t
    have hF := (hasDerivAt_linearWeightedSquarePrimitive he hR0 hR2 hR').const_mul (v "h")
    rw [(lin_read_complex v t).2]
    refine (hF.congr_deriv ?_).congr_of_eventuallyEq (hread.mono fun _ hx => hx.2)
    unfold linZ
    field_simp; ring

private theorem lin_complex_applies (useCopy square : Bool) :
    let r := (if square then nestedLinearSquare else nestedLinearOrdinary) (if useCopy then copyRule else original)
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body := by
  let v : String → ℂ := if square then linSquareSample else nestedLinearSample
  refine ⟨v, ?_, ?_⟩
  · cases square
    · exact (lin_complex_conds useCopy v).2 (by norm_num [v, nestedLinearSample, linB])
    · exact (lin_complex_square_conds useCopy v).2 (by norm_num [v, linSquareSample, linB])
  · have hQ : Continuous (linQ v) := by unfold linQ; fun_prop
    have hQt : linQ v (-1) = 1 := by cases square <;> norm_num [v, linQ, nestedLinearSample, linSquareSample]
    have hP : linQ v (-1) ∈ Complex.slitPlane := by rw [hQt]; exact Complex.one_mem_slitPlane
    have hS := (complex_root_sq_eq_and_hasDerivAt (linQ v (-1)) ⟨intValue_complex_two, .inl hP⟩
      ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP))).2.continuousAt.comp hQ.continuousAt
    have hU : ContinuousAt (linU v) (-1) := (by fun_prop : ContinuousAt (fun x : ℂ => v "d" + v "e" * x) (-1)).add
      (hS.const_mul (v "f"))
    have hUt : linU v (-1) = 2 := by
      change v "d" + v "e" * (-1) + v "f" * ComplexFunctions.sqrt (linQ v (-1)) = _
      rw [hQt, complex_sqrt_one]
      cases square <;> norm_num [v, nestedLinearSample, linSquareSample]
    have hD : linU v (-1) ∈ Complex.slitPlane := by rw [hUt]; exact .inl (by norm_num)
    have hb : ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) (copyRule).body := by
      filter_upwards [hQ.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP), hU (Complex.isOpen_slitPlane.mem_nhds hD)] with x hx hy
      exact (lin_read_complex v x).1.mpr ⟨.inl hx, .inl hy⟩
    cases square <;> cases useCopy <;> exact hb

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate : CalculusRule :=
  nestedLinearOrdinary original

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  lin_ordinary_holds_complex false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredNondegenerate
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies false false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  lin_square_holds_complex false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCenteredPerfectSquare
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies false true

def rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate : CalculusRule :=
  nestedLinearOrdinary copyRule

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  lin_ordinary_holds_complex true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredNondegenerate
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies true false

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_holds_complex :
    rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  lin_square_holds_complex true

theorem rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare_applies_complex :
    let r := rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03CenteredPerfectSquare
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex v c) ∧
      ∀ᶠ x in 𝓝 (-1 : ℂ), DefinedWithPowers .complex PowerExtension.complex (Function.update v "x" x) r.body :=
  lin_complex_applies true true

end OSR.Rubi
