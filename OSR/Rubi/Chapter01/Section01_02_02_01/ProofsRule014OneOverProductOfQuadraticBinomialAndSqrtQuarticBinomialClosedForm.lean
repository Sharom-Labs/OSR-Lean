module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1, rule 14: a real form

The amplitude `arcsin (√2 q x/√(q² x² - 1))` of the printed result, with `q² = e/d`, is never real,
because the integrand is real for `q² x² > 1` only.  `s ↦ √2/s` keeps the parameter `1/2` and gives
the real amplitude `arcsin (√(q² x² - 1)/(q x))`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `-1 + e/d x²`. -/
def rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.radicand : Expr :=
  .app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
    (.pow (.var "x") (.int 2)))

/-- `√(-1 + e/d x²)/(√(e/d) x)`. -/
def rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.sine : Expr :=
  .app2 .mul (.app2 .root radicand (.int 2)) (.pow (.app2 .mul (.app2 .root
    (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")) (.int (-1)))

/-- `√(a + c x⁴)`. -/
def rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.root : Expr :=
  .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)

/-- 1.2.2.1 #14 with a real amplitude:
`(e/d x² - 1)/(2 e x √(a + c x⁴)) + √(e/d x² - 1) √(1 + e/d x²)/(√2 d √(e/d) √(a + c x⁴))
(F(φ, 1/2) - E(φ, 1/2))` with `sin φ = √(e/d x² - 1)/(√(e/d) x)`. -/
def rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm : CalculusRule := {rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
  id := rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "RealForm"
  result := .app2 .add
    (.app2 .mul rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.radicand (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2)
      (.var "e")) (.var "x")) rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.root) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.radicand (.int 2))
      (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d")
        (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)))
      (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "d"))
        (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2)))
          rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.root) (.int (-1))))
      (.app2 .add
        (.head ⟨"rubi1", "EllipticF"⟩ (.args [.app1 .arcsin rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.sine,
          .app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))]))
        (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "EllipticE"⟩ (.args
          [.app1 .arcsin rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.sine,
            .app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))])))))}

def rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads : List HeadSemantics := [OSR.Heads.ellipticF, OSR.Heads.ellipticE]

/-- The derivatives at an amplitude `arcsin (√(p x² - 1)/(√p x))` with parameter `1/2`. -/
theorem Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude {p t : ℝ} (hp : 0 < p) (h : 1 < p * t ^ 2) :
    (-1 ≤ √(-1 + p * t ^ 2) * (√p * t)⁻¹ ∧ √(-1 + p * t ^ 2) * (√p * t)⁻¹ ≤ 1) ∧
    Heads.RealEllipticDomain (Real.arcsin (√(-1 + p * t ^ 2) * (√p * t)⁻¹)) 2⁻¹ ∧
    HasDerivAt (fun v => Heads.realEllipticF (Real.arcsin (√(-1 + p * v ^ 2) * (√p * v)⁻¹)) 2⁻¹)
      (√2 * √p * (√(-1 + p * t ^ 2) * √(1 + p * t ^ 2))⁻¹) t ∧
    HasDerivAt (fun v => Heads.realEllipticE (Real.arcsin (√(-1 + p * v ^ 2) * (√p * v)⁻¹)) 2⁻¹)
      (√(1 + p * t ^ 2) * (√2 * √p * t ^ 2 * √(-1 + p * t ^ 2))⁻¹) t := by
  have h1 : 0 < -1 + p * t ^ 2 := by linarith
  have h2 : 0 < 1 + p * t ^ 2 := by linarith
  have ht : t ≠ 0 := by
    rintro rfl
    norm_num at h
  have q1 := Real.sq_sqrt h1.le
  have q2 := Real.sq_sqrt h2.le
  have q3 := Real.sq_sqrt hp.le
  have p1 := Real.sqrt_pos.2 h1
  have p2 := Real.sqrt_pos.2 h2
  have p3 := Real.sqrt_pos.2 hp
  have t2 : 0 < p * t ^ 2 := by linarith
  have eY : (√(-1 + p * t ^ 2) * (√p * t)⁻¹) ^ 2 = 1 - (p * t ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, mul_pow, q1, q3]
    field_simp
    ring
  have hY : 0 < 1 - (1 - (p * t ^ 2)⁻¹) := by
    have := inv_pos.2 t2
    linarith
  have b := neg_one_le_and_le_one_of_sq_eq eY hY.le
  have hS : 1 - 2⁻¹ * Real.sin (Real.arcsin (√(-1 + p * t ^ 2) * (√p * t)⁻¹)) ^ 2 =
      (1 + p * t ^ 2) / (2 * (p * t ^ 2)) := by
    rw [Real.sin_arcsin b.1 b.2, eY]
    field_simp
    ring
  have hd : Heads.RealEllipticDomain (Real.arcsin (√(-1 + p * t ^ 2) * (√p * t)⁻¹)) 2⁻¹ := by
    refine realEllipticDomain_arcsin b.1 b.2 ?_
    rw [eY]
    have := inv_pos.2 t2
    linarith
  have dr : HasDerivAt (fun v => -1 + p * v ^ 2) (p * (2 * t)) t :=
    (((hasDerivAt_pow 2 t).const_mul p).const_add (-1)).congr_deriv (by simp)
  have dl : HasDerivAt (fun v => √p * v) √p t := by simpa using (hasDerivAt_id t).const_mul √p
  have dw : HasDerivAt (fun v => √(-1 + p * v ^ 2) * (√p * v)⁻¹)
      ((√p * t ^ 2 * √(-1 + p * t ^ 2))⁻¹) t := by
    refine ((dr.sqrt h1.ne').fun_mul (dl.fun_inv (mul_ne_zero p3.ne' ht))).congr_deriv ?_
    generalize √(-1 + p * t ^ 2) = r at *
    generalize √p = s at *
    field_simp
    rw [q1, ← q3]
    ring
  have da := hasDerivAt_arcsin_of_sq dw eY hY
  have e1 : √(1 - (1 - (p * t ^ 2)⁻¹)) = (√p * |t|)⁻¹ := by
    rw [sub_sub_cancel, Real.sqrt_inv, Real.sqrt_mul hp.le, Real.sqrt_sq_eq_abs]
  have e2 : √((1 + p * t ^ 2) / (2 * (p * t ^ 2))) = √(1 + p * t ^ 2) * (√2 * (√p * |t|))⁻¹ := by
    rw [Real.sqrt_div h2.le, Real.sqrt_mul zero_le_two, Real.sqrt_mul hp.le, Real.sqrt_sq_eq_abs,
      div_eq_mul_inv]
  have a0 := abs_pos.2 ht
  have a2 := sq_abs t
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s0 := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  refine ⟨b, hd, (hasDerivAt_realEllipticF_comp (g := fun v => Real.arcsin (√(-1 + p * v ^ 2) * (√p * v)⁻¹)) hd da
    hS).congr_deriv ?_, (hasDerivAt_realEllipticE_comp (g := fun v => Real.arcsin (√(-1 + p * v ^ 2) * (√p * v)⁻¹)) da
    hS).congr_deriv ?_⟩ <;>
    rw [e1, e2, ← a2] <;>
    field_simp

theorem rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.ellipticE, Heads.ellipticF, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real (fun h hh => hE h (by simp at hh; subst hh; simp [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads]))).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real (fun h hh => hE h (by simp at hh; subst hh; simp [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads]))).dom
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real (fun h hh => hE h (by simp at hh; subst hh; simp [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads]))).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real (fun h hh => hE h (by simp at hh; subst hh; simp [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.heads]))).dom
  simp [rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.radicand, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.root, rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRealForm.sine,
    rubi01_02_02_01Rule014OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hab, ha, -, ⟨-, hp⟩, d0, e0⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  obtain ⟨p, hpe⟩ : ∃ p, e * d⁻¹ = p := ⟨_, rfl⟩
  have he : e = d * p := by rw [← hpe]; field_simp
  have hc : c = -a * p ^ 2 := by
    have : d ^ 2 * (c + a * p ^ 2) = 0 := by rw [he] at hab; linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 d0)]
  simp only [hpe] at hp ⊢
  have e1 : ∀ v, a + c * v ^ 4 = -a * ((-1 + p * v ^ 2) * (1 + p * v ^ 2)) := fun v => by
    rw [hc]; ring
  have near : ∀ᶠ v in 𝓝 t, 1 < p * v ^ 2 := by
    filter_upwards [hF1, hF2] with v h1 h2
    have h3 : 0 < a + c * v ^ 4 := pos_of_sqrt_ne fun h =>
      ne_zero_of_or_pow_neg_one_defined_real h2 (fun h => mul_ne_zero h.1 h.2) (by rw [h, mul_zero])
    rw [e1] at h3
    have h4 : 0 < 1 + p * v ^ 2 := by positivity
    have h5 := pos_of_mul_pos_left (pos_of_mul_pos_right h3 (by linarith)) h4.le
    linarith
  have ht := near.self_of_nhds
  have hq := Real.sqrt_pos.2 hp
  have s2 := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  have ha' := Real.sqrt_pos.2 (neg_pos.2 ha)
  have sA : ∀ v, 1 < p * v ^ 2 →
      √(a + c * v ^ 4) = √(-a) * (√(-1 + p * v ^ 2) * √(1 + p * v ^ 2)) := fun v hv => by
    rw [e1, Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
  have pos : ∀ v, 1 < p * v ^ 2 → v ≠ 0 ∧ 0 < √(-1 + p * v ^ 2) ∧ 0 < √(1 + p * v ^ 2) :=
    fun v hv => ⟨by rintro rfl; norm_num at hv, Real.sqrt_pos.2 (by linarith),
      Real.sqrt_pos.2 (by linarith)⟩
  have hA : ∀ᶠ v in 𝓝 t, √(a + c * v ^ 4) ≠ 0 := near.mono fun v hv => by
    obtain ⟨-, h1, h2⟩ := pos v hv
    rw [sA v hv]
    positivity
  have r1 : ∀ v, √(-1 + p * v ^ 2) * (v⁻¹ * (√p)⁻¹) = √(-1 + p * v ^ 2) * (√p * v)⁻¹ :=
    fun v => by rw [mul_inv, mul_comm v⁻¹]
  simp only [r1]
  have dom : ∀ᶠ v in 𝓝 t, 1 ≤ p * v ^ 2 := near.mono fun v hv => hv.le
  have dom' : ∀ᶠ v in 𝓝 t, 0 ≤ 1 + p * v ^ 2 := .of_forall fun v => by positivity
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := near.mono fun v hv => (pos v hv).1
  have dl : ∀ᶠ v in 𝓝 t, -1 ≤ √(-1 + p * v ^ 2) * (√p * v)⁻¹ :=
    near.mono fun v hv => (Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude hp hv).1.1
  have du : ∀ᶠ v in 𝓝 t, √(-1 + p * v ^ 2) * (√p * v)⁻¹ ≤ 1 :=
    near.mono fun v hv => (Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude hp hv).1.2
  have dF : ∀ᶠ v in 𝓝 t,
      Heads.RealEllipticDomain (Real.arcsin (√(-1 + p * v ^ 2) * (√p * v)⁻¹)) 2⁻¹ :=
    near.mono fun v hv => (Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude hp hv).2.1
  have hqx : ∀ᶠ v in 𝓝 t, ¬√p = 0 ∧ ¬v = 0 ∨
      (PowerExtension.realWithHeads E).powDefined (√p * v) (-1) := h0.mono fun v hv => .inl ⟨hq.ne', hv⟩
  have arg := And.intro (And.intro (And.intro (Or.inl d0 : ¬d = 0 ∨
    (PowerExtension.realWithHeads E).powDefined d (-1)) dom) (And.intro (And.intro (Or.inl d0 : ¬d = 0 ∨
    (PowerExtension.realWithHeads E).powDefined d (-1)) hp.le) hqx)) (And.intro dl du)
  refine ⟨⟨⟨.inl d0, hF1, (h0.and hA).mono fun v hv => .inl ⟨⟨e0, hv.1⟩, hv.2⟩⟩,
    ⟨⟨⟨.inl d0, dom⟩, .inl d0, dom'⟩, ⟨⟨.inl d0, hp.le⟩, hF1⟩,
      hA.mono fun v hv => .inl ⟨⟨d0, hq.ne'⟩, hv⟩⟩,
    ⟨arg, dF⟩, arg, .of_forall fun v => .inl (by norm_num)⟩, ?_⟩
  obtain ⟨-, -, gF, gE⟩ := Section01_02_02_01.hasDerivAt_elliptic_at_arcsin_sqrt_amplitude hp ht
  obtain ⟨t0, R0, S0⟩ := pos t ht
  have R2 := Real.sq_sqrt (show 0 ≤ -1 + p * t ^ 2 by linarith)
  have S2 := Real.sq_sqrt (show 0 ≤ 1 + p * t ^ 2 by linarith)
  have q2 := Real.sq_sqrt hp.le
  have w2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have dr : HasDerivAt (fun v => -1 + p * v ^ 2) (p * (2 * t)) t :=
    (((hasDerivAt_pow 2 t).const_mul p).const_add (-1)).congr_deriv (by simp)
  have ds : HasDerivAt (fun v => 1 + p * v ^ 2) (p * (2 * t)) t :=
    (((hasDerivAt_pow 2 t).const_mul p).const_add 1).congr_deriv (by simp)
  have g1 := ((dr.sqrt (by linarith)).fun_mul ((ds.sqrt (by linarith)).fun_inv S0.ne')).fun_mul
    (hasDerivAt_inv t0)
  have g := ((g1.const_mul (e⁻¹ * 2⁻¹)).fun_add
    ((gF.fun_sub gE).const_mul ((√p)⁻¹ * (d⁻¹ * (√2)⁻¹)))).const_mul (√(-a))⁻¹
  refine (g.congr_of_eventuallyEq (near.mono fun v hv => ?_)).congr_deriv ?_
  · obtain ⟨v0, h1, h2⟩ := pos v hv
    have R2 := Real.sq_sqrt (show 0 ≤ -1 + p * v ^ 2 by linarith)
    dsimp only
    rw [sA v hv]
    generalize Heads.realEllipticF _ _ = Y
    generalize Heads.realEllipticE _ _ = Z
    nth_rewrite 1 [← R2]
    generalize √(-1 + p * v ^ 2) = R at *
    generalize √(1 + p * v ^ 2) = S at *
    field_simp
    ring
  · rw [sA t ht, he, show d + d * p * t ^ 2 = d * √(1 + p * t ^ 2) ^ 2 by rw [S2]; ring]
    generalize √(-1 + p * t ^ 2) = R at *
    generalize √(1 + p * t ^ 2) = S at *
    generalize √p = q at *
    generalize √2 = w at *
    generalize √(-a) = k at *
    subst q2
    have t2 : q ^ 2 * t ^ 2 = R ^ 2 + 1 := by linarith
    have hS : S ^ 2 = R ^ 2 + 2 := by linarith
    field_simp
    rw [w2, hS]
    linear_combination 4 * (R ^ 2 + 2) * t2

end OSR.Rubi
