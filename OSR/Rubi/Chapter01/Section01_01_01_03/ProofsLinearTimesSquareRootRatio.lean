module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootsOfRealSum
import OSR.Toolkit.SlitPlaneFromDefined
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! Primitives of a linear form times a ratio of square roots. -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Instance: `a = b = c = e = f = 1`, `d = -1`, at `x = 0`. -/
theorem rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm_holds_real :
    rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.conditions
    rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.body rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.result
  have L := InterpretationLaws.real
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have rootTwo (u : ℝ) : FieldInterpretation.real.root u 2 = √u := real_root_two u
  have rootTwoDefined (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have ar (u : ℝ) : FieldInterpretation.real.fn .arcsin u = Real.arcsin u := rfl
  have ad (u : ℝ) : FieldInterpretation.real.fnDefined .arcsin u ↔ -1 ≤ u ∧ u ≤ 1 := Iff.rfl
  simp only [rootTwo, rootTwoDefined, ar, ad, neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, true_and, and_true] at hc hF ⊢
  obtain ⟨he, hc0, he0, _, hd, hf⟩ := hc
  have c0 : 0 < c := hc0
  have e0 : 0 < e := he0
  have rel (v : ℝ) : (c + d * v) * e = c * (e - f * v) := by linear_combination v * he
  have hF' : ∀ᶠ v in 𝓝 t, (0 < c + d * v) ∧ 0 < e + f * v := by
    filter_upwards [hF, hF.eventually_nhds] with v hv hn
    exact ⟨linear_pos_of_near (.inr hd) (hn.mono fun _ h => h.1), pos_of_real_sqrt_ne_zero hv.2.2⟩
  have hp (v : ℝ) (h : 0 < c + d * v) : 0 < e - f * v := pos_of_mul_pos_right (rel v ▸ mul_pos h e0) c0.le
  have hlim (v : ℝ) (h : 0 < c + d * v ∧ 0 < e + f * v) : -1 < f * v * e⁻¹ ∧ f * v * e⁻¹ < 1 := by
    rw [← div_eq_mul_inv, lt_div_iff₀ e0, div_lt_iff₀ e0, neg_one_mul, one_mul]
    exact ⟨by linarith [h.2], by linarith [hp v h.1]⟩
  let Q (v : ℝ) := e ^ 2 - f ^ 2 * v ^ 2
  let S (v : ℝ) := √(Q v)
  let R := √(c * e)
  let M (v : ℝ) := b * f * v - 2 * (b * e - a * f)
  have hq (v : ℝ) (h : 0 < c + d * v ∧ 0 < e + f * v) : 0 < Q v := by
    rw [show Q v = (e + f * v) * (e - f * v) by dsimp only [Q]; ring]
    exact mul_pos h.2 (hp v h.1)
  have ht := hF'.self_of_nhds
  have s0 : 0 < S t := Real.sqrt_pos.2 (hq t ht)
  have s2 : S t ^ 2 = Q t := Real.sq_sqrt (hq t ht).le
  have dQ : HasDerivAt Q (-(f ^ 2 * (2 * t))) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, mul_one, pow_one] using
      (((hasDerivAt_id' t).fun_pow 2).const_mul (f ^ 2)).const_sub (e ^ 2)
  have dS : HasDerivAt S (-(f ^ 2 * t) / S t) t := by
    refine (dQ.sqrt (hq t ht).ne').congr_deriv ?_
    change -(f ^ 2 * (2 * t)) / (2 * S t) = _
    field_simp [s0.ne']
  have dM : HasDerivAt M (b * f) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (b * f)).sub_const (2 * (b * e - a * f))
  have dU : HasDerivAt (fun v => f * v * e⁻¹) (f * e⁻¹) t := by
    simpa using ((hasDerivAt_id' t).const_mul f).mul_const e⁻¹
  have hu := hlim t ht
  have dA : HasDerivAt (fun v => Real.arcsin (f * v * e⁻¹)) (f / S t) t := by
    refine ((Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne).comp t dU).congr_deriv ?_
    have er : 1 - (f * t * e⁻¹) ^ 2 = Q t / e ^ 2 := by dsimp only [Q]; field_simp [e0.ne']
    rw [er, Real.sqrt_div (hq t ht).le, Real.sqrt_sq e0.le]
    change 1 / (S t / e) * (f * e⁻¹) = _
    field_simp [s0.ne', e0.ne']
  have r2 : R ^ 2 = c * e := Real.sq_sqrt (mul_pos c0 e0).le
  have eRatio : √(c + d * t) * (√(e + f * t))⁻¹ = R * (e - f * t) / (e * S t) := by
    have R0 : 0 < R := Real.sqrt_pos.2 (mul_pos c0 e0)
    have v0 : 0 < √(e + f * t) := Real.sqrt_pos.2 ht.2
    have u2 := Real.sq_sqrt ht.1.le
    have v2 := Real.sq_sqrt ht.2.le
    have F : Q t = (e + f * t) * (e - f * t) := by dsimp only [Q]; ring
    have lhs : 0 < √(c + d * t) * (√(e + f * t))⁻¹ := by have U0 := Real.sqrt_pos.2 ht.1; positivity
    have rhs : 0 < R * (e - f * t) / (e * S t) := by have V0 := hp t ht.1; positivity
    apply (pow_left_inj₀ lhs.le rhs.le (by decide : 2 ≠ 0)).1
    rw [mul_pow, inv_pow, u2, v2, div_pow, mul_pow, mul_pow, r2, s2, F]
    have ur := (eq_div_iff e0.ne').2 (rel t)
    rw [ur]
    have v0' : t * f + e ≠ 0 := by rw [mul_comm t f, add_comm]; exact ht.2.ne'
    field_simp [e0.ne', ht.2.ne', v0', (hp t ht.1).ne']
  have dF := ((dM.const_mul R).fun_mul dS).mul_const (2 * e * f ^ 2)⁻¹
  have dG := (dA.const_mul (-(R * (b * e - 2 * a * f)))).mul_const (2 * f ^ 2)⁻¹
  refine ⟨_, _, dF.fun_add dG, ?_, ?_⟩
  · rw [mul_assoc, eRatio]
    field_simp [s0.ne', e0.ne', hf]
    dsimp only [M]
    rw [s2]
    dsimp only [Q]
    ring
  · filter_upwards [hF'] with v hv
    have hh := hlim v hv
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | exact (mul_pos c0 e0).le | exact (hq v hv).le | exact hh.1.le | exact hh.2.le | positivity
    · dsimp only [S, Q, R, M]
      ring

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Instance: `a = b = c = e = f = 1`, `d = -1`, at `x = 0`. -/
theorem rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm_holds_complex :
    rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.conditions
    rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.body rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm.result
  have L := InterpretationLaws.complex
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_03Rule008LinearTimesSqrtLinearOverSqrtLinearClosedForm,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have rt (u : ℂ) : FieldInterpretation.complex.root u 2 = ComplexFunctions.sqrt u := rfl
  have rd (u : ℂ) : FieldInterpretation.complex.rootDefined u 2 ↔ u ∈ Complex.slitPlane ∨ u = 0 := and_iff_right intValue_complex_two
  have ar (u : ℂ) : FieldInterpretation.complex.fn .arcsin u = ComplexFunctions.arcsin u := rfl
  have ad (u : ℂ) : FieldInterpretation.complex.fnDefined .arcsin u ↔ 1 - u ^ 2 ∈ Complex.slitPlane := Iff.rfl
  simp only [rt, rd, ar, ad, complex_lt_iff, Complex.zero_re, Complex.zero_im,
    neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨cim, c0⟩, ⟨eim, e0⟩, _, hd, hf⟩ := hc
  have ec : (c.re : ℂ) = c := by apply Complex.ext <;> simp [cim]
  have ee : (e.re : ℂ) = e := by apply Complex.ext <;> simp [eim]
  have e0' : e ≠ 0 := by rw [← ee]; exact_mod_cast e0.ne'
  let V (v : ℂ) := e + f * v
  let U (v : ℂ) := e - f * v
  let Q (v : ℂ) := e ^ 2 - f ^ 2 * v ^ 2
  let S (v : ℂ) := ComplexFunctions.sqrt (Q v)
  let R := ComplexFunctions.sqrt (c * e)
  let M (v : ℂ) := b * f * v - 2 * (b * e - a * f)
  have hF' : ∀ᶠ v in 𝓝 t, c + d * v ∈ Complex.slitPlane ∧ V v ∈ Complex.slitPlane := by
    filter_upwards [hF, hF.eventually_nhds] with v hv hn
    exact ⟨slitPlane_of_eventually_defined (u := fun w => c + d * w) (u' := d)
        (by simpa only [id, mul_one] using ((hasStrictDerivAt_id v).const_mul d).const_add c)
        (hn.mono fun _ hh => hh.1) (fun _ => hd),
      mem_slitPlane_of_sqrt_ne_zero hv.2.1 hv.2.2⟩
  have rel (v : ℂ) : c + d * v = (c.re / e.re : ℝ) * U v := by
    dsimp only [U]
    push_cast
    rw [ec, ee, div_mul_eq_mul_div, eq_div_iff e0']
    linear_combination v * he
  have relQ (v : ℂ) : Q v = V v * U v := by dsimp only [Q, V, U]; ring
  have relZ (v : ℂ) : Q v = (e.re ^ 2 : ℝ) * (1 - (f * v * e⁻¹) ^ 2) := by
    dsimp only [Q]
    push_cast
    rw [ee]; field_simp [e0']
  have sqe : ComplexFunctions.sqrt ((e.re ^ 2 : ℝ) : ℂ) = e := by
    rw [complex_sqrt_ofReal (sq_nonneg _), Real.sqrt_sq e0.le, ee]
  have sqce : ComplexFunctions.sqrt (c.re / e.re : ℝ) * e = R := by
    have er := (Real.sqrt_pos.2 e0).ne'
    calc
      _ = ((√(c.re / e.re) * e.re : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ee, complex_sqrt_ofReal (div_pos c0 e0).le]
      _ = ((√(c.re * e.re) : ℝ) : ℂ) := by
        congr 1
        rw [Real.sqrt_div c0.le, Real.sqrt_mul c0.le]
        nth_rw 2 [← Real.sq_sqrt e0.le]
        field_simp [er]
      _ = R := by
        rw [← complex_sqrt_ofReal (mul_pos c0 e0).le, Complex.ofReal_mul, ec, ee]
  have roots (v : ℂ) (hv : c + d * v ∈ Complex.slitPlane ∧ V v ∈ Complex.slitPlane) :
      Q v ∈ Complex.slitPlane ∧ 1 - (f * v * e⁻¹) ^ 2 ∈ Complex.slitPlane ∧
      S v = ComplexFunctions.sqrt (V v) * ComplexFunctions.sqrt (U v) ∧
      ComplexFunctions.sqrt (c + d * v) = ComplexFunctions.sqrt (c.re / e.re : ℝ) * ComplexFunctions.sqrt (U v) ∧
      S v = e * ComplexFunctions.sqrt (1 - (f * v * e⁻¹) ^ 2) := by
    obtain ⟨u0, hu⟩ := mem_slitPlane_and_sqrt_of_pos_mul (div_pos c0 e0) (rel v) hv.1
    have sum : V v + U v = (2 * e : ℂ) := by dsimp only [V, U]; ring
    have posSum : FieldInterpretation.complex.lt 0 ((V v + U v) ^ 2) := by
      rw [sum, ← ee]
      have eh : (2 * (e.re : ℂ)) ^ 2 = (((2 * e.re) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [eh, complex_lt_iff]
      simp only [Complex.zero_im, Complex.ofReal_im, Complex.zero_re, Complex.ofReal_re, true_and]
      positivity
    obtain ⟨hr, hs⟩ := RootMulLawWhenSumIsReal.complex.mul (V v) (U v) (.inl posSum)
      ((rd _).2 (.inl hv.2)) ((rd _).2 (.inl u0)) (Toolkit.complex_sqrt_ne_zero hv.2) (Toolkit.complex_sqrt_ne_zero u0)
    have hQ : Q v ∈ Complex.slitPlane := by
      rw [relQ]
      exact ((rd _).1 hr).resolve_right (mul_ne_zero (Complex.slitPlane_ne_zero hv.2) (Complex.slitPlane_ne_zero u0))
    obtain ⟨hz, hz'⟩ := mem_slitPlane_and_sqrt_of_pos_mul (sq_pos_of_pos e0) (relZ v) hQ
    rw [sqe] at hz'
    exact ⟨hQ, hz, by rw [show S v = ComplexFunctions.sqrt (Q v) from rfl, relQ]; exact hs, hu, hz'⟩
  have ht := hF'.self_of_nhds
  obtain ⟨tQ, tZ, tS, tU, tSZ⟩ := roots t ht
  have s0 : S t ≠ 0 := Toolkit.complex_sqrt_ne_zero tQ
  have s2 : S t ^ 2 = Q t := by dsimp only [S, ComplexFunctions.sqrt]; exact Complex.cpow_ofNat_inv_pow _ 2
  have dQ : HasStrictDerivAt Q (-(f ^ 2 * (2 * t))) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (((hasStrictDerivAt_pow 2 t).const_mul (f ^ 2)).const_sub (e ^ 2))
  have dS : HasDerivAt S (-(f ^ 2 * t) / S t) t := by
    refine (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp dQ tQ).hasDerivAt.congr_deriv ?_
    change -(f ^ 2 * (2 * t)) / (2 * S t) = _
    field_simp [s0]
  have dM : HasDerivAt M (b * f) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (b * f)).sub_const (2 * (b * e - a * f))
  have dU : HasDerivAt (fun v => f * v * e⁻¹) (f * e⁻¹) t := by
    simpa using ((hasDerivAt_id' t).const_mul f).mul_const e⁻¹
  have dA : HasDerivAt (fun v => ComplexFunctions.arcsin (f * v * e⁻¹)) (f / S t) t := by
    refine ((SymbolicDerivative.FnC.hasStrictDerivAt_arcsin tZ).hasDerivAt.comp t dU).congr_deriv ?_
    change 1 / ComplexFunctions.sqrt (1 - (f * t * e⁻¹) ^ 2) * (f * e⁻¹) = _
    rw [tSZ]
    field_simp [e0', Toolkit.complex_sqrt_ne_zero tZ]
  have eRatio : ComplexFunctions.sqrt (c + d * t) * (ComplexFunctions.sqrt (e + f * t))⁻¹ = R * U t / (e * S t) := by
    rw [tU, ← sqce, tS]
    have sU0 : ComplexFunctions.sqrt (U t) ≠ 0 := right_ne_zero_of_mul (tS ▸ s0)
    have sq : ComplexFunctions.sqrt (U t) ^ 2 = U t := by dsimp only [ComplexFunctions.sqrt]; exact Complex.cpow_ofNat_inv_pow _ 2
    change _ = _ / (e * (ComplexFunctions.sqrt (e + f * t) * ComplexFunctions.sqrt (U t)))
    generalize ComplexFunctions.sqrt (U t) = su at sq sU0 ⊢
    rw [← sq]
    field_simp [e0', sU0, Toolkit.complex_sqrt_ne_zero ht.2]
  have dF := ((dM.const_mul R).fun_mul dS).mul_const (2 * e * f ^ 2)⁻¹
  have dG := (dA.const_mul (-(R * (b * e - 2 * a * f)))).mul_const (2 * f ^ 2)⁻¹
  refine ⟨_, _, dF.fun_add dG, ?_, ?_⟩
  · rw [mul_assoc, eRatio]
    field_simp [s0, e0', hf]
    dsimp only [M, U]
    rw [s2]
    dsimp only [Q]
    ring
  · filter_upwards [hF'] with v hv
    obtain ⟨hQ, hZ, -, -, -⟩ := roots v hv
    have Rdom : c * e ∈ Complex.slitPlane := by
      rw [← ec, ← ee, ← Complex.ofReal_mul, Complex.ofReal_mem_slitPlane]
      exact mul_pos c0 e0
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | exact Or.inl hQ | exact Or.inl Rdom | exact hZ | exact e0' |
        exact mul_ne_zero (mul_ne_zero two_ne_zero e0') (pow_ne_zero 2 hf) |
        exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hf)
    · dsimp only [S, Q, R, M]
      ring

end OSR.Rubi
