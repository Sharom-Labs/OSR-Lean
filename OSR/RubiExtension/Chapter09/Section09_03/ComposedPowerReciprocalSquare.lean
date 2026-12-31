module

public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerSubstitution
public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.LinearCombination
import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerAppell

@[expose] public section

/-! The reciprocal-square coordinate and the three-term pole split. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}

noncomputable def reciprocalCoordinate (P : PowerExtension I) (c d n x : K) : K :=
  (innerBase P c d n x)⁻¹

noncomputable def reciprocalSquareBase (a b v : K) : K := a+b*v^2

noncomputable def reciprocalSquareWeight (P : PowerExtension I) (a b c p v : K) : K :=
  P.pow (reciprocalSquareBase a b v) p / (v*(1-c*v))

def ReciprocalSquareStatement (P : PowerExtension I) : Prop :=
  ∀ (a b c d n p t : K) (G : K → K),
    d ≠ 0 → n ≠ 0 → P.powDefined t n → innerBase P c d n t ≠ 0 →
    let V := reciprocalCoordinate P c d n
    1-c*V t ≠ 0 → P.powDefined (reciprocalSquareBase a b (V t)) p →
    HasDerivAt G (reciprocalSquareWeight P a b c p (V t)) (V t) →
    HasDerivAt (fun x => -G (V x)/n) (t⁻¹ * P.pow (reciprocalSquareBase a b (V t)) p) t

private theorem reciprocal_square_transfer (L : InterpretationLaws I P) : ReciprocalSquareStatement P := by
  intro a b c d n p t G hd hn hx hw V hcv _ hG
  let X := P.pow t n
  let W := innerBase P c d n t
  have ht := L.pow.ne_zero _ _ hx
  have hX := L.alg.ne_zero _ _ hx
  have hW : W ≠ 0 := hw
  have hc : 1-c*V t = d*X/W := by
    change 1-c*W⁻¹ = d*X/W
    field_simp
    dsimp only [W, X, innerBase]
    ring
  have hdW : HasDerivAt (innerBase P c d n) (d*(n*X/t)) t :=
    ((L.pow.hasDerivAt_pow_div hx).const_mul d).const_add c
  have hV : HasDerivAt V (-(d*(n*X/t))/W^2) t := hdW.fun_inv hw
  refine ((hG.comp t hV).neg.div_const n).congr_deriv ?_
  change -(reciprocalSquareWeight P a b c p (V t) * (-(d*(n*X/t))/W^2))/n = _
  rw [reciprocalSquareWeight, hc]
  generalize P.pow (reciprocalSquareBase a b (V t)) p = Y
  change -(Y / (W⁻¹*(d*X/W)) * (-(d*(n*X/t))/W^2))/n = t⁻¹*Y
  change X ≠ 0 at hX
  field_simp [ht, hW, hX]
  <;> ring

noncomputable def reciprocalSplitChild (a b c : K) (F₁ F₂ F₃ : K → K) (v : K) : K := by
  classical
  let t := reciprocalSquareBase a b v
  exact if c = 0 then F₁ t / 2 else F₁ t / 2 + c * F₂ v + c^2/(2*b) * F₃ t

def ReciprocalSquareSplitStatement (P : PowerExtension I) : Prop :=
  ∀ (a b c d n p t : K) (F₁ F₂ F₃ : K → K),
    b ≠ 0 → d ≠ 0 → n ≠ 0 → P.powDefined t n → innerBase P c d n t ≠ 0 →
    let V := reciprocalCoordinate P c d n
    let U := reciprocalSquareBase a b
    1-c*V t ≠ 0 → 1+c*V t ≠ 0 → P.powDefined (U (V t)) p →
    HasDerivAt F₁ (P.pow (U (V t)) p / (U (V t)-a)) (U (V t)) →
    (c ≠ 0 → HasDerivAt F₂ (P.pow (U (V t)) p / (1-c^2*(V t)^2)) (V t)) →
    (c ≠ 0 → HasDerivAt F₃ (P.pow (U (V t)) p / (1-(c^2/b)*(U (V t)-a))) (U (V t))) →
    HasDerivAt (fun x => -reciprocalSplitChild a b c F₁ F₂ F₃ (V x)/n)
      (t⁻¹ * P.pow (U (V t)) p) t

private theorem reciprocal_square_split (S : ReciprocalSquareStatement P) : ReciprocalSquareSplitStatement P := by
  intro a b c d n p t F₁ F₂ F₃ hb hd hn hx hw V U hcv hcv' hp H₁ H₂ H₃
  let v := V t
  have hv : v ≠ 0 := inv_ne_zero hw
  have hcv₁ : 1-c*v ≠ 0 := hcv
  have hcv₂ : 1+c*v ≠ 0 := hcv'
  have hB : U v-a = b*v^2 := by dsimp [U, reciprocalSquareBase]; ring
  have hD : 1-(c^2/b)*(U v-a) = 1-c^2*v^2 := by rw [hB]; field_simp
  have hprod : 1-c^2*v^2 = (1-c*v)*(1+c*v) := by ring
  have hU : HasDerivAt U (2*b*v) v := by
    refine (((hasDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv ?_
    norm_num
    ring
  have H1 := ((H₁.comp v hU).div_const 2)
  apply S a b c d n p t _ hd hn hx hw hcv hp
  by_cases hc : c = 0
  · have H := H1.congr_deriv (show (P.pow (U v) p/(U v-a) * (2*b*v))/2 =
        reciprocalSquareWeight P a b c p v by
      rw [hB, reciprocalSquareWeight, hc]
      field_simp [hv]
      simp [U])
    exact H.congr_of_eventuallyEq (.of_forall fun w => by
      simp only [reciprocalSplitChild, if_pos hc, Function.comp_def, U])
  · have H := (H1.fun_add ((H₂ hc).const_mul c)).fun_add (((H₃ hc).comp v hU).const_mul (c^2/(2*b)))
    have H' := H.congr_deriv (show
        (P.pow (U v) p/(U v-a) * (2*b*v))/2 + c*(P.pow (U v) p/(1-c^2*v^2)) +
        c^2/(2*b)*(P.pow (U v) p/(1-(c^2/b)*(U v-a)) * (2*b*v)) =
        reciprocalSquareWeight P a b c p v by
      rw [hD, hB, reciprocalSquareWeight]
      change _ = P.pow (U v) p / (v*(1-c*v))
      have hn : 1-c^2*v^2 ≠ 0 := hprod ▸ mul_ne_zero hcv₁ hcv₂
      generalize P.pow (U v) p = Y
      calc
        _ = Y * (v⁻¹+c/(1-c^2*v^2)+c^2*v/(1-c^2*v^2)) := by
          field_simp [hv, hn]
        _ = _ := by
          have hcanc : c/(1-c^2*v^2)+c^2*v/(1-c^2*v^2) = c/(1-c*v) := by
            rw [← add_div, hprod, show c+c^2*v = c*(1+c*v) by ring,
              mul_div_mul_right _ _ hcv₂]
          have hs : v⁻¹ + c/(1-c*v) = 1/(v*(1-c*v)) := by
            rw [inv_eq_one_div, div_add_div _ _ hv hcv₁]
            congr 1
            ring
          rw [add_assoc, hcanc, hs, mul_one_div])
    exact H'.congr_of_eventuallyEq (.of_forall fun w => by
      simp only [reciprocalSplitChild, if_neg hc, Function.comp_def, U])

theorem reciprocal_square_holds_real : ReciprocalSquareStatement PowerExtension.real :=
  reciprocal_square_transfer InterpretationLaws.real

theorem reciprocal_square_holds_complex : ReciprocalSquareStatement PowerExtension.complex :=
  reciprocal_square_transfer InterpretationLaws.complex

theorem reciprocal_square_split_holds_real : ReciprocalSquareSplitStatement PowerExtension.real :=
  reciprocal_square_split reciprocal_square_holds_real

theorem reciprocal_square_split_holds_complex : ReciprocalSquareSplitStatement PowerExtension.complex :=
  reciprocal_square_split reciprocal_square_holds_complex

/-- The middle term of the split is the existing two-quadratic Appell kernel. -/
theorem reciprocal_square_middle (L : InterpretationLaws I P)
    {F : K → K → K → K → K → K} {Off : K → Prop} (H : AppellF1DerivativeLaws I P F Off)
    (defOff : ∀ z p, Off z → P.powDefined (1-z) p) {a b c p v : K} (ha : a ≠ 0)
    (ht : P.powDefined (a+b*v^2) p) (h₁ : Off (-(b/a)*v^2)) (h₂ : Off (c^2*v^2)) :
    HasDerivAt (fun x => P.pow (a+b*x^2) p / P.pow (1-(-(b/a)*x^2)) p *
      (x * F (1/2) (-p) 1 (-(b/a)*x^2) (c^2*x^2))) (P.pow (a+b*v^2) p/(1-c^2*v^2)) v := by
  have hv : HasDerivAt (fun x : K => x^2) (2*v) v := by simpa using hasDerivAt_pow 2 v
  have hN := defOff _ p h₁
  have hR := affine_power_ratio L ha hv ht hN
  have hA := square_appell_moment H (p := p) (q := -1) (j := 0) (by decide) (Or.inl le_rfl) h₁ h₂
  simp only [squareAppellMoment, zero_add, Int.cast_zero, div_one, zpow_one, zpow_zero, one_mul, neg_neg] at hA
  refine (hR.fun_mul hA).congr_deriv ?_
  have he : P.pow (1-c^2*v^2) (-1) = (1-c^2*v^2)⁻¹ := by
    simpa only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] using L.pow.pow_int (1-c^2*v^2) (-1)
  have hu := L.alg.ne_zero _ _ hN
  rw [zero_mul, zero_add, he, ← mul_assoc, div_mul_cancel₀ _ hu, div_eq_mul_inv]

end OSR.RubiExtension.ComposedPowers
