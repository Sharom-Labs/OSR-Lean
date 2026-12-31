module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SquareRootCalc
import OSR.RubiExtension.Toolkit.SquareNormalization

@[expose] public section

/-! Signed conic substitution at an inner square root with even monomial order. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [RCLike K]
  {I : FieldInterpretation K} {P : PowerExtension I}

noncomputable def conicU (I : FieldInterpretation K) (A B x : K) : K := I.root (A+B*x^2) 2

noncomputable def conicY (I : FieldInterpretation K) (A B r x : K) : K :=
  x / I.root (conicU I A B x+r) 2

noncomputable def conicWeight (P : PowerExtension I) (B C D r p : K) (m : ℤ) (y : K) : K :=
  y^m * (r+B*y^2) * P.pow (2*r+B*y^2) (((m : K)-1)/2) * P.pow (C+D*r+D*B*y^2) p

/-- The square-root equation has a signed coordinate, valid also at the regular origin. -/
theorem signed_coordinate (L : InterpretationLaws I P) (Q : SquareRootLaws I) {A B r t : K}
    (hr : r^2 = A) (ha : I.rootDefined (A+B*t^2) 2) (ha0 : A+B*t^2 ≠ 0)
    (hb : I.rootDefined (conicU I A B t+r) 2) (hb0 : conicU I A B t+r ≠ 0) :
    let u := conicU I A B t
    let h := I.root (u+r) 2
    let y := conicY I A B r t
    h ≠ 0 ∧ h^2 = 2*r+B*y^2 ∧ u = r+B*y^2 ∧ y*h = t ∧
      HasDerivAt (conicY I A B r) (h/(2*u)) t := by
  intro u h y
  have hu2 : u^2 = A+B*t^2 := Q.sq _ ha
  have hh2 : h^2 = u+r := Q.sq _ hb
  have hu0 : u ≠ 0 := fun e => ha0 (by simpa [e] using hu2.symm)
  have hh0 : h ≠ 0 := fun e => hb0 (by simpa [e] using hh2.symm)
  have ey : y*h = t := div_mul_cancel₀ _ hh0
  have eq : B*y^2 = u-r := by
    apply (mul_right_cancel₀ hb0 : (_ : K) * (u+r) = _ → _)
    rw [← hh2, mul_assoc B, ← mul_pow, ey, hh2]
    linear_combination -hu2 + hr
  refine ⟨hh0, by rw [eq, hh2]; ring, by rw [eq]; ring, ey, ?_⟩
  have hx : HasDerivAt (fun x => A+B*x^2) (B*(2*t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul B).const_add A
  have hU : HasDerivAt (conicU I A B) (2⁻¹*u⁻¹*(B*(2*t))) t := by
    unfold u conicU
    exact (Q.deriv (A+B*t^2) ha ha0).comp t hx
  have hshape : (fun x => conicU I A B x ^ 2) =ᶠ[𝓝 t] (fun x => A+B*x^2) :=
    (hx.continuousAt.eventually (L.pow.defined_nhds _ _ (L.root_pow _ _ ha ha0))).mono
      fun x hx => Q.sq _ (L.root_of_half _ 2⁻¹ 1 hx (by norm_num))
  have hu : HasDerivAt (conicU I A B) (B*t/u) t := by
    refine (OSR.RubiExtension.Toolkit.hasDerivAt_of_sheet_square hU hx hu0 hshape).congr_deriv ?_
    dsimp only [u]
    ring
  have hh : HasDerivAt (fun x => I.root (conicU I A B x+r) 2) (2⁻¹*h⁻¹*(B*t/u)) t :=
    by simpa only [Function.comp_def, h] using (Q.deriv (u+r) hb hb0).comp t (hu.add_const r)
  refine ((hasDerivAt_id' t).fun_div hh hh0).congr_deriv ?_
  change (1*h-t*(2⁻¹*h⁻¹*(B*t/u)))/h^2 = _
  field_simp [hu0, hh0]
  linear_combination hu2 - hr + (u-r-h^2)*hh2

/-- Real or principal complex reading; the constant center is supplied by its square equation. -/
def SignedConicStatement (P : PowerExtension I) : Prop :=
  ∀ (A B C D r p t : K) (m : ℤ) (G : K → K),
    B ≠ 0 → r^2 = A → Even m →
    I.rootDefined (A+B*t^2) 2 → A+B*t^2 ≠ 0 →
    let u := conicU I A B t
    I.rootDefined (u+r) 2 → u+r ≠ 0 → P.powDefined (C+D*u) p →
    (0 ≤ m ∨ t ≠ 0) →
    HasDerivAt G (conicWeight P B C D r p m (conicY I A B r t)) (conicY I A B r t) →
    HasDerivAt (fun x => 2 * G (conicY I A B r x)) (t^m * P.pow (C+D*u) p) t

private theorem signed_conic (L : InterpretationLaws I P) (Q : SquareRootLaws I) : SignedConicStatement P := by
  intro A B C D r p t m G _ hr _ ha ha0 u hb hb0 _ _ hG
  let h := I.root (u+r) 2
  let y := conicY I A B r t
  obtain ⟨hh0, hH, hu, hxy, hd⟩ := signed_coordinate L Q hr ha ha0 hb hb0
  change h^2 = 2*r+B*y^2 at hH
  change u = r+B*y^2 at hu
  change y*h = t at hxy
  have hu0 : u ≠ 0 := fun e => ha0 (by
    have hs : u^2 = A+B*t^2 := Q.sq _ ha
    simpa [e] using hs.symm)
  have hH' : 2*r+B*y^2 = u+r := by rw [hu]; ring
  have hp : P.pow (2*r+B*y^2) (((m : K)-1)/2) = h^(m-1) := by
    rw [hH', show ((m : K)-1)/2 = (2 : K)⁻¹ * (((m-1 : ℤ) : K)) by push_cast; ring]
    rw [(L.alg.mul_int _ _ _ (L.root_pow _ _ hb hb0)).2, L.pow_half _ hb0]
  refine ((hG.comp t hd).const_mul 2).congr_deriv ?_
  change 2 * (conicWeight P B C D r p m y * (h/(2*u))) = _
  have hv : C+D*r+D*B*y^2 = C+D*u := by rw [hu]; ring
  rw [conicWeight, ← hu, hv, hp, ← hxy, mul_zpow, zpow_sub_one₀ hh0]
  field_simp [hh0, hu0]
  ring

theorem signed_conic_holds_real : SignedConicStatement PowerExtension.real :=
  signed_conic InterpretationLaws.real (SquareRootLaws.real .none)

theorem signed_conic_holds_complex : SignedConicStatement PowerExtension.complex :=
  signed_conic InterpretationLaws.complex (SquareRootLaws.complex .none)

end OSR.RubiExtension.ComposedPowers
