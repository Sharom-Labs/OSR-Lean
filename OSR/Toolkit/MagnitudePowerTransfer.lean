module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.PowerSplit

@[expose] public section

/-! # Merge powers on the magnitudes of two factors without multiplying their phases -/

namespace OSR.Toolkit.MagnitudePowerTransfer
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev inv (a : Expr) := Expr.pow a (.int (-1))
abbrev magnitude := Expr.app1 .abs
abbrev phase (a : Expr) := mul a (inv (magnitude a))

def merged (u z w m p : Expr) : Expr :=
  mul (mul (.pow (phase u) m) (.pow (phase z) p))
    (mul (.pow (magnitude u) (add m p)) (.pow (magnitude w) p))

structure Laws {𝕜 : Type} [RCLike 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) where
  absDefined : ∀ u, I.fnDefined .abs u
  pos : ∀ {u}, u ≠ 0 → I.lt 0 (I.fn .abs u)
  powPos : ∀ {r p}, I.lt 0 r → P.powDefined r p
  absMul : ∀ u v, I.fn .abs (u * v) = I.fn .abs u * I.fn .abs v
  split : ∀ {u m}, P.powDefined u m →
    P.powDefined (u * (I.fn .abs u)⁻¹) m ∧
    P.pow (u * (I.fn .abs u)⁻¹) m * P.pow (I.fn .abs u) m = P.pow u m
  mulPow : ∀ {r s p}, I.lt 0 r → I.lt 0 s → P.pow (r * s) p = P.pow r p * P.pow s p
  addPow : ∀ {r m p}, I.lt 0 r → P.pow r (m+p) = P.pow r m * P.pow r p

theorem real : Laws .real .real where
  absDefined := fun _ => trivial
  pos := abs_pos.2
  powPos := Or.inl
  absMul := abs_mul
  split := by
    intro u m hm
    have h0 := InterpretationLaws.real.pow.ne_zero _ _ hm
    have hr := abs_pos.mpr h0
    change PowerExtension.real.powDefined (u * |u|⁻¹) m ∧ (u * |u|⁻¹) ^ m * |u| ^ m = u ^ m
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · obtain ⟨-, j, rfl⟩ := hm.resolve_left hneg.not_gt
      have hw : u * |u|⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hr.ne')
      refine ⟨InterpretationLaws.real.pow.int_defined _ _ hw, ?_⟩
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow]
      congr 1
      field_simp
    · rw [abs_of_pos hpos, mul_inv_cancel₀ h0, Real.one_rpow, one_mul]
      exact ⟨.inl zero_lt_one, rfl⟩
  mulPow := fun hr hs => Real.mul_rpow hr.le hs.le
  addPow := fun hr => Real.rpow_add hr _ _

private theorem cpow_mul_positive {r : ℝ} {u : ℂ} (hr : 0 < r) (hu : u ≠ 0) (p : ℂ) :
    (u * (r : ℂ)) ^ p = u ^ p * (r : ℂ) ^ p := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu hr0), Complex.cpow_def_of_ne_zero hu,
    Complex.cpow_def_of_ne_zero hr0, ← Complex.exp_add, Complex.log_mul_ofReal r hr u hu,
    Complex.ofReal_log hr.le]
  congr 1
  ring

theorem complex : Laws .complex .complex where
  absDefined := fun _ => trivial
  pos := by
    intro u h
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr h
    exact ⟨by simp [FieldInterpretation.complex], by simpa [FieldInterpretation.complex] using hp⟩
  powPos := by
    intro r p hr
    obtain ⟨t, ht, rfl⟩ := exists_real_of_pos hr
    exact .inl (Complex.ofReal_mem_slitPlane.mpr ht)
  absMul := fun _ _ => by simp [FieldInterpretation.complex]
  split := by
    intro u m hm
    let r := (‖u‖ : ℂ)
    have h0 := InterpretationLaws.complex.pow.ne_zero _ _ hm
    have hrR : 0 < ‖u‖ := norm_pos_iff.mpr h0
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr hrR.ne'
    let w := u * r⁻¹
    have hw : w ≠ 0 := mul_ne_zero h0 (inv_ne_zero hr)
    change PowerExtension.complex.powDefined w m ∧ w ^ m * r ^ m = u ^ m
    refine ⟨?_, ?_⟩
    · have hpos : FieldInterpretation.complex.lt 0 r := ⟨by simp [r], by simpa [r] using hrR⟩
      have := powDefined_pos_mul_complex r⁻¹ u m (inv_pos_complex r hpos) hm
      simpa [w, mul_comm] using this
    · rw [← cpow_mul_positive hrR hw, show w*r = u by dsimp [w]; field_simp]
  mulPow := by
    intro r s p hr hs
    obtain ⟨t, ht, rfl⟩ := exists_real_of_pos hs
    obtain ⟨q, hq, rfl⟩ := exists_real_of_pos hr
    exact cpow_mul_positive ht (Complex.ofReal_ne_zero.mpr hq.ne') p
  addPow := by
    intro r m p hr
    obtain ⟨t, ht, rfl⟩ := exists_real_of_pos hr
    exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')

theorem values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P)
    {u z w m p : 𝕜} (eq : z = u*w) (hu : P.powDefined u m) (hz : P.powDefined z p) :
    let a := I.fn .abs u; let b := I.fn .abs z; let c := I.fn .abs w
    a ≠ 0 ∧ b ≠ 0 ∧ P.powDefined (u*a⁻¹) m ∧ P.powDefined (z*b⁻¹) p ∧
      P.powDefined a (m+p) ∧ P.powDefined c p ∧
      (P.pow (u*a⁻¹) m * P.pow (z*b⁻¹) p) * (P.pow a (m+p) * P.pow c p) = P.pow u m * P.pow z p := by
  dsimp only
  have u0 := L.pow.ne_zero _ _ hu
  have z0 := L.pow.ne_zero _ _ hz
  have w0 := right_ne_zero_of_mul (eq ▸ z0)
  have a := S.pos u0
  have b := S.pos z0
  have c := S.pos w0
  obtain ⟨du, eu⟩ := S.split hu
  obtain ⟨dz, ez⟩ := S.split hz
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := m) a), L.pow.ne_zero _ _ (S.powPos (p := p) b), du, dz,
    S.powPos a, S.powPos c, ?_⟩
  rw [← eu, ← ez, S.addPow a, show I.fn .abs z = I.fn .abs u * I.fn .abs w by rw [eq, S.absMul], S.mulPow a c]
  ring

abbrev base (a b : String) (y : Expr) := add (v a) (mul (v b) y)
abbrev sqExpr (y : Expr) := Expr.pow y (.int 2)
abbrev product (a b c d : String) (y : Expr) :=
  add (mul (v a) (v c)) (mul (mul (v b) (v d)) (sqExpr y))
abbrev monomial (a m : String) := Expr.pow (mul (v a) (v "x")) (v m)

/-- Combine two equally powered factors on the magnitude of their product. -/
def paired (u v z p : Expr) : Expr :=
  mul (mul (.pow (phase u) p) (.pow (phase v) p)) (.pow (magnitude z) p)

theorem paired_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P)
    {u v z p : 𝕜} (eq : z = u*v) (hu : P.powDefined u p) (hv : P.powDefined v p) :
    let a := I.fn .abs u; let b := I.fn .abs v
    a ≠ 0 ∧ b ≠ 0 ∧ P.powDefined (u*a⁻¹) p ∧ P.powDefined (v*b⁻¹) p ∧
      P.powDefined (I.fn .abs z) p ∧
      (P.pow (u*a⁻¹) p * P.pow (v*b⁻¹) p) * P.pow (I.fn .abs z) p = P.pow u p * P.pow v p := by
  dsimp only
  have u0 := L.pow.ne_zero _ _ hu
  have v0 := L.pow.ne_zero _ _ hv
  have a := S.pos u0
  have b := S.pos v0
  obtain ⟨du, eu⟩ := S.split hu
  obtain ⟨dv, ev⟩ := S.split hv
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := p) a), L.pow.ne_zero _ _ (S.powPos (p := p) b), du, dv,
    S.powPos (S.pos (eq.symm ▸ mul_ne_zero u0 v0)), ?_⟩
  rw [← eu, ← ev, eq, S.absMul, S.mulPow a b]
  ring

end OSR.Toolkit.MagnitudePowerTransfer
