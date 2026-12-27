module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRule039
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.ReductionDerivative
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # A real sine elliptic integral with no ordering of the two coefficients. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The chart uses `sqrt (a+b)`, not the order of `a²` and `b²`. -/
def rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum : CalculusRule := { rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm with
  id := "integration.rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum"
  conditions := [.gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .eq (.var "A") (.var "B"), .ne (.var "f") (.int 0)] }

/-- This variant keeps the original elliptic integral. -/
def rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum.heads : List HeadSemantics := [Heads.ellipticPi]

/-- RUBI 4.1.3.1 #39, over ℝ. -/
theorem rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum.heads rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum, rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨hab0, hAB, f0⟩ := hcs
  subst hAB
  have h : ∀ᶠ v in 𝓝 t, 0 < Real.sin (e + f * v) ∧ 0 < a + b * Real.sin (e + f * v) :=
    hF.2.mono fun v hv => by
      have := ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
      exact ⟨pos_of_sqrt_ne (left_ne_zero_of_mul this), pos_of_sqrt_ne (right_ne_zero_of_mul this)⟩
  have o1 : ∀ v, 0 < Real.sin (e + f * v) → 0 < 1 * Real.sin (e + f * v) := fun v h => by
    rwa [one_mul]
  have hl := h.mono fun v hv => cos_div_one_add_sign_mul_sin_mem_Icc (.inl rfl) (o1 v hv.1)
  have hdF := h.mono fun v hv => realEllipticDomain_arcsin_cos_div_one_add_sin (a := a) (b := b) (.inl rfl) (o1 v hv.1) hab0
    (by rw [one_mul]; exact hv.2)
  have dg := hasDerivAt_arcsin_cos_div_one_add_sin (.inl rfl) (o1 t h.self_of_nhds.1)
  have hS := one_sub_mul_sin_arcsin_cos_div_sq (a := a) (b := b) (.inl rfl) (o1 t h.self_of_nhds.1) hab0
  simp only [one_mul] at hl hdF dg hS
  have hl1 := hl.mono fun v hv => hv.1
  have hl2 := hl.mono fun v hv => hv.2
  have hdE := hdF.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have h' := h.mono fun v hv => (⟨hv, by linarith [hv.1]⟩ : _ ∧ 0 < 1 + Real.sin (e + f * v))
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have hN : ∀ v, 0 < Real.sin (e + f * v) → 1 - -1 * Real.sin (-Real.arcsin (Real.cos (e + f * v) *
      (1 + Real.sin (e + f * v))⁻¹)) ^ 2 = 2 / (1 + Real.sin (e + f * v)) := fun v hv => by
    have := sin_sq_arcsin_cos_div_one_add_sin (σ := 1) (.inl rfl) (by rwa [one_mul])
    simp only [one_mul] at this
    rw [Real.sin_neg, neg_sq, this]; field_simp; ring
  have hdP : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-1) (-Real.arcsin (Real.cos (e + f * v) *
      (1 + Real.sin (e + f * v))⁻¹)) ((b + -a) * (a + b)⁻¹) := by
    filter_upwards [h', hdF] with v hv hd
    refine ⟨fun s hs => ?_, ?_, fun h => absurd h (by norm_num)⟩
    · have := hd s hs
      rwa [mul_neg, Real.sin_neg, neg_sq]
    · rw [hN v hv.1.1]; have := hv.2; positivity
  rw [← neg_sq, ← Real.sin_neg] at hS
  have p1 : 0 < 1 + Real.sin (e + f * t) := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((hasDerivAt_realEllipticPi_comp (g := fun v => -Real.arcsin (Real.cos (e + f * v) * (1 + Real.sin (e + f * v))⁻¹))
    hdP.self_of_nhds dg.fun_neg hS (hN t pS)).const_mul
    (4 * A * ((√(a + b))⁻¹ * f⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => rfl)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hab0.le]
  have q1 := Real.sq_sqrt p1.le
  have r1 := Real.sqrt_pos.2 p1
  have r2 := Real.sqrt_pos.2 pS
  have r3 := Real.sqrt_pos.2 pA
  have r4 := Real.sqrt_pos.2 hab0
  nth_rw 1 [← q1]
  generalize √(a + b * Real.sin (e + f * t)) = Y at *
  generalize √(a + b) = Z at *
  generalize √(1 + Real.sin (e + f * t)) = X at *
  field_simp
  rw [q1, Real.sq_sqrt zero_le_two]; ring


/-- `a = 4`, `b = 3` is outside the old order condition. -/
theorem rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum_instance :
    let env : String → ℝ := fun k => if k = "a" then 4 else if k = "b" then 3 else if k = "e" then Real.pi / 2 else if k = "x" then 0 else 1
    AllConditionsHold .real .real env rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum.conditions ∧ TermIsDefined .real .real env rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum.body := by
  norm_num [rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSum, rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_two_real,
    intValue?_neg_one_real]

/-- Square roots of slit-plane numbers on the same side of the real axis have a ratio with positive real part. -/
private theorem re_sqrt_mul_inv_sqrt_pos {u v : ℂ} (h : 0 ≤ u.im * v.im)
    (hu : u ∈ Complex.slitPlane) (hv : v ∈ Complex.slitPlane) :
    0 < (ComplexFunctions.sqrt u * (ComplexFunctions.sqrt v)⁻¹).re := by
  have sq (w : ℂ) : ComplexFunctions.sqrt w ^ 2 = w := by simp [ComplexFunctions.sqrt]
  have hs (w : ℂ) : 2 * (ComplexFunctions.sqrt w).re * (ComplexFunctions.sqrt w).im = w.im := by
    have hh := congrArg Complex.im (sq w)
    rw [pow_two, Complex.mul_im] at hh
    linarith
  have h1 := complex_sqrt_re hu
  have h2 := complex_sqrt_re hv
  have hn := Complex.normSq_pos.2 (complex_sqrt_ne_zero hv)
  have hz : 0 ≤ (ComplexFunctions.sqrt u).im * (ComplexFunctions.sqrt v).im := by
    apply nonneg_of_mul_nonneg_left (b := (2 * (ComplexFunctions.sqrt u).re) * (2 * (ComplexFunctions.sqrt v).re)) _ (by positivity)
    convert h using 1
    rw [← hs u, ← hs v]; ring
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, neg_div, mul_neg, sub_neg_eq_add]
  exact add_pos_of_pos_of_nonneg (mul_pos h1 (div_pos h2 hn)) (by rw [← mul_div_assoc]; positivity)

/-- The real part of the coefficient sum is positive and the scale `b` is positive real. -/
def rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex : CalculusRule := { rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm with
  id := "integration.rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex"
  conditions := [.gt (.var "b") (.int 0), .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .eq (.var "A") (.var "B"), .ne (.var "f") (.int 0)] }

/-- The inherited elliptic integral of the third kind. -/
def rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex.heads : List HeadSemantics := [Heads.ellipticPi]

theorem rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex.heads rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨ellipticPi_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have T := BranchCutPointLaws.complex E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex, rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨⟨hb, hb'⟩, ⟨h1, h2⟩, rfl, f0⟩ := hcs
  obtain ⟨β, β0, rfl⟩ := exists_real_pos_eq_of_im_eq_zero hb hb'
  have lp : ∀ r : ℝ, 0 < r → (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (r : ℂ) := fun r h =>
    ⟨rfl, Complex.ofReal_im r, by simpa using h⟩
  have p1 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (a + (β : ℂ)) := ⟨rfl, h1, h2⟩
  have ha0 : a.im = 0 := by simpa [Complex.add_im] using h1
  have hW : a + (β : ℂ) ∈ Complex.slitPlane := (R.pos _ p1).1.2.resolve_right (R.pos _ p1).2
  have h : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      a + β * Complex.sin (e + f * v) ∈ Complex.slitPlane := by
    filter_upwards [hF.1.1, hF.1.2, hF.2] with v g1 g2 g3
    have g3 := K.ne_zero_of_ne_zero_or_powDefined_neg_one (g3.imp_left fun h => mul_ne_zero h.1 h.2)
    exact ⟨mem_slitPlane_of_sqrt_ne_zero g1 (left_ne_zero_of_mul g3), mem_slitPlane_of_sqrt_ne_zero g2 (right_ne_zero_of_mul g3)⟩
  have g := h.mono fun v hv => T.radicands_and_hasDerivAt_cos_div_one_add_sin
    (I := FieldInterpretation.complex.withHeadInterpretation E) (d := 1) (β := 1)
    (a := 0) (f := f) (e := e) (t := v)
    (EllipticIntegralDerivativeLaws.complex E) R (PositivityLaws.complex E)
    (SqrtOneSubDivLaw.complex E) (one_pow 2) R.one_pos (by simpa using R.one_pos) (by simpa using R.one_pos)
    (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).2 hv.1)
    (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).2 hv.1)
  simp only [SquareRootDefinedAndNonzero, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, one_mul, mul_one, intValue?_two_complex,
    true_and] at g
  have hw2 : ∀ v : ℂ, 1 + Complex.sin (e + f * v) ≠ 0 →
      1 - -1 * (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2 =
        2 * (1 + Complex.sin (e + f * v))⁻¹ := fun v hv => by
    have := Complex.sin_sq_add_cos_sq (e + f * v)
    field_simp
    linear_combination this
  have hi : ∀ u : ℂ, u ∈ Complex.slitPlane → u⁻¹ ∈ Complex.slitPlane := fun u hu =>
    have h0 := Complex.slitPlane_ne_zero hu
    (T.inv u ⟨⟨intValue?_two_complex, .inl hu⟩, h0⟩).1.1.2.resolve_right (inv_ne_zero h0)
  have hm (v : ℂ) (hv : Complex.sin (e + f * v) ∈ Complex.slitPlane)
      (hz : a + β * Complex.sin (e + f * v) ∈ Complex.slitPlane) :
      let s := Complex.sin (e + f * v)
      let w := Complex.cos (e + f * v) * (1 + s)⁻¹
      let m := (β + -a) * (a + β)⁻¹
      1 - m * w ^ 2 ∈ Complex.slitPlane ∧
        ComplexFunctions.sqrt (1 - m * w ^ 2) = ComplexFunctions.sqrt 2 * (ComplexFunctions.sqrt (a + β))⁻¹ *
          (ComplexFunctions.sqrt (a + β * s) * (ComplexFunctions.sqrt (1 + s))⁻¹) := by
    dsimp only
    generalize hsin : Complex.sin (e + f * v) = s at hv hz ⊢
    have hu' : 1 + s ∈ Complex.slitPlane := by
      rw [add_comm]; exact squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1
        (T.add s 1 R.one_pos (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 hv))
    have hZ : 0 < (ComplexFunctions.sqrt (a + β * s) * (ComplexFunctions.sqrt (1 + s))⁻¹).re :=
      re_sqrt_mul_inv_sqrt_pos (by simpa [Complex.add_im, Complex.mul_im, ha0, pow_two, mul_assoc] using (show 0 ≤ β * s.im ^ 2 by positivity)) hz hu'
    have hC : 0 < (ComplexFunctions.sqrt 2 * (ComplexFunctions.sqrt (a + β))⁻¹).re := by
      rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
      have hW0 : (ComplexFunctions.sqrt (a + β)).im = 0 := by
        have st : ComplexFunctions.sqrt (a + (β : ℂ)) ^ 2 = a + β := by simp [ComplexFunctions.sqrt]
        have hh := congrArg Complex.im st
        simp [pow_two, Complex.mul_im, Complex.add_im, ha0] at hh
        nlinarith [complex_sqrt_re hW]
      rw [hW0]; simp only [neg_zero, zero_div, mul_zero, sub_zero]
      exact mul_pos (complex_sqrt_re (by norm_num [Complex.mem_slitPlane_iff])) (div_pos (complex_sqrt_re hW)
        (Complex.normSq_pos.2 (complex_sqrt_ne_zero hW)))
    have hreal : (ComplexFunctions.sqrt 2 * (ComplexFunctions.sqrt (a + β))⁻¹).im = 0 := by
      have hz (z : ℂ) (h : z ∈ Complex.slitPlane) (him : z.im = 0) : (ComplexFunctions.sqrt z).im = 0 := by
        have hh : ComplexFunctions.sqrt z ^ 2 = z := by simp [ComplexFunctions.sqrt]
        have hh' := congrArg Complex.im hh
        rw [pow_two, Complex.mul_im, him] at hh'
        have := complex_sqrt_re h
        nlinarith
      simp [Complex.mul_im, Complex.inv_im, hz _ hW (by simp [Complex.add_im, ha0]),
        hz 2 (by norm_num [Complex.mem_slitPlane_iff]) (by simp)]
    apply mem_slitPlane_and_sqrt_eq_of_sq_eq
    · rwa [Complex.mul_re, hreal, zero_mul, sub_zero, mul_pos_iff_of_pos_left hC]
    · have sq (z : ℂ) : ComplexFunctions.sqrt z ^ 2 = z := by simp [ComplexFunctions.sqrt]
      simp only [mul_pow, inv_pow, sq]
      have hh := Complex.sin_sq_add_cos_sq (e + f * v)
      rw [hsin] at hh
      field_simp [Complex.slitPlane_ne_zero hW, Complex.slitPlane_ne_zero hu']
      linear_combination ((β : ℂ) - a) * hh
  have hs : ∀ᶠ v in 𝓝 t,
      1 - (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2 ∈ Complex.slitPlane ∧
      1 - (β + -a) * (a + β)⁻¹ * (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2
        ∈ Complex.slitPlane ∧
      1 - -1 * (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2
        ∈ Complex.slitPlane := by
    filter_upwards [g, h] with v hv hz
    refine ⟨?_, ?_, ?_⟩
    · rw [neg_sq]; exact hv.2.1.1.1.resolve_right hv.2.1.1.2
    · rw [neg_sq]; exact (hm v hz.1 hz.2).1
    · have h0 := hv.1.1.resolve_right hv.1.2
      rw [hw2 v hv.1.2]
      refine (mem_slitPlane_and_sqrt_of_pos_mul (r := 2⁻¹) (by norm_num) ?_ (hi _ h0)).1
      push_cast; ring
  obtain ⟨p3, p4⟩ := hasDerivAt_ellipticPi_arcsin_complex hs g.self_of_nhds.2.2.2.fun_neg
  have hsn := (hs.mono fun v hv => complex_arcsin_neg (by simpa using hv.1))
  have k0 := complex_sqrt_ne_zero hW
  refine ⟨⟨⟨.inl hW, .inl ⟨f0, k0⟩⟩, ⟨⟨g.mono fun v hv => .inl hv.1.2, hs.mono fun v hv => by
    simpa using hv.1⟩, .inl (Complex.slitPlane_ne_zero hW)⟩,
      (p3.and hsn).mono fun v hv => hv.2 ▸ hv.1⟩,
    ((p4.const_mul (4 * A * ((ComplexFunctions.sqrt (a + β))⁻¹ * f⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
      (hsn.mono fun v hv => by dsimp only; rw [hv])⟩
  obtain ⟨⟨-, q1⟩, ⟨-, q2⟩, ⟨-, q3⟩, -⟩ := g.self_of_nhds
  have q4 := hw2 t q1
  rw [q4, neg_sq, q2, (hm t h.self_of_nhds.1 h.self_of_nhds.2).2]
  have h0 := h.self_of_nhds
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  have k1 := complex_sqrt_ne_zero h0.1
  have k2 := complex_sqrt_ne_zero h0.2
  have k3 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => two_ne_zero (α := ℂ) (by rw [← sq 2, h]; ring)
  have k4 : ComplexFunctions.sqrt (1 + Complex.sin (e + f * t)) ≠ 0 := fun h => q1 (by
    rw [← sq (1 + Complex.sin (e + f * t)), h]; ring)
  have k5 := sq (1 + Complex.sin (e + f * t))
  have k6 := sq 2
  generalize ComplexFunctions.sqrt (1 + Complex.sin (e + f * t)) = Z at *
  generalize ComplexFunctions.sqrt (a + β * Complex.sin (e + f * t)) = Y at *
  generalize ComplexFunctions.sqrt (a + β) = W at *
  generalize ComplexFunctions.sqrt (Complex.sin (e + f * t)) = X at *
  generalize ComplexFunctions.sqrt 2 = q at *
  field_simp
  rw [k6, k5]
  ring

/-- Positive `a+b` includes `a = 4, b = 3` with a nonreal sine value. -/
theorem rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex_instance :
    let env : String → ℂ := fun k => if k = "a" then 4 else if k = "b" then 3 else if k = "e" then ComplexFunctions.arcsin (1 + Complex.I) else if k = "x" then 0 else 1
    AllConditionsHold .complex .complex env rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex.conditions ∧ TermIsDefined .complex .complex env rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex.body := by
  norm_num [rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedFormPositiveSumComplex, rubi04_01_03_01Rule039LinearInSinOverProductOfSqrtSinAndSqrtOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, OSR.Toolkit.sin_arcsin,
    Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ComplexFunctions.sqrt,
    Complex.cpow_ne_zero_iff, intValue?_two_complex, intValue?_neg_one_complex, ← Complex.inv_def]
  constructor <;> intro h <;> have hh := congrArg Complex.re h <;> norm_num [Complex.add_re, Complex.mul_re, Complex.add_im] at hh

end OSR.Rubi
