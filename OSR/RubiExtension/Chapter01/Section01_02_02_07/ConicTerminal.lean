module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SignedWeight
public import OSR.RubiExtension.Toolkit.RationalIntegral

@[expose] public section

/-! # The weighted conic reduces to an ordinary rational integral

The signed chart keeps the original center. Rational partial fractions
then handle repeated, split, and real irreducible poles alike.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit Polynomial

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

noncomputable section

def signedConicInverseSquare (d e z : K) : K := d*z^2/(1-e*z^2)

def conicResidual (a b c d e : K) (w : Polynomial K) (m j : ℤ) (z : K) : K :=
  let t := signedConicInverseSquare d e z
  weight m w.eval t * (linear d e t)^j / (quadratic a b c t)^2 / (1-e*z^2)

omit [CharZero K] in
private theorem conic_residual_germ (w : Polynomial K) (m j : ℤ) {a b c d e z : K}
    (hz : 1-e*z^2 ≠ 0)
    (hm : m < 0 → signedConicInverseSquare d e z ≠ 0)
    (hD : linear d e (signedConicInverseSquare d e z) ≠ 0)
    (hT : quadratic a b c (signedConicInverseSquare d e z) ≠ 0) :
    RationalGerm z (conicResidual a b c d e w m j) := by
  let G (v : K) := 1-e*v^2
  have hG : RationalGerm z G := (RationalGerm.constant 1).sub ((RationalGerm.pow 2).const_mul e)
  have ht : RationalGerm z (signedConicInverseSquare d e) := ((RationalGerm.pow 2).const_mul d).div hG hz
  have hLin : RationalGerm z (fun v => linear d e (signedConicInverseSquare d e v)) :=
    (RationalGerm.constant d).add (ht.const_mul e)
  have hQuad : RationalGerm z (fun v => quadratic a b c (signedConicInverseSquare d e v)) :=
    by simpa only [quadratic, sq] using
      ((RationalGerm.constant a).add (ht.const_mul b)).add ((ht.mul ht).const_mul c)
  have hQuadSq : RationalGerm z (fun v => quadratic a b c (signedConicInverseSquare d e v)^2) := by
    simpa only [sq] using hQuad.mul hQuad
  exact ((((ht.zpow m hm).mul (ht.poly_comp w)).mul (hLin.zpow j (fun _ => hD))).div hQuadSq
    (pow_ne_zero 2 hT)).div hG hz

private theorem conic_of_rational_integral (L : InterpretationLaws I P)
    (close : ∀ {z : K} {g : K → K}, RationalGerm z g → ∃ F : K → K, HasDerivAt F (g z) z)
    (w : Polynomial K) (m j : ℤ) {a b c d e x : K} (hd : d ≠ 0)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hT : quadratic a b c (x^2) ≠ 0)
    (hD : I.rootDefined (linear d e (x^2)) 2)
    (hp : P.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K))) :
    let root := fun v => I.root (linear d e (v^2)) 2
    ∃ F : K → K, HasDerivAt (fun v => F (conicParameter root v))
      (x^(2*m) * w.eval (x^2) * P.pow (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : K)) /
        quadratic a b c (x^2)^2) x := by
  let root := fun v => I.root (linear d e (v^2)) 2
  let z := conicParameter root x
  have hD₀ := L.pow.ne_zero _ _ hp
  have hr := L.root_ne_zero hD hD₀
  obtain ⟨hg,ht⟩ := conic_parameter_sq hd hr (L.root_sq _ hD)
  have hz : 1-e*z^2 ≠ 0 := by change 1-e*(x/root x)^2 ≠ 0; rw [hg]; exact div_ne_zero hd (pow_ne_zero _ hr)
  have ht' : signedConicInverseSquare d e z = x^2 := ht
  obtain ⟨F,hF⟩ := close (conic_residual_germ w m j hz
    (by rw [ht']; exact fun hm => pow_ne_zero _ (hx.resolve_right (not_le.2 hm)))
    (by rwa [ht']) (by rwa [ht']))
  have hf : HasDerivAt F (weight m w.eval (x^2) * (linear d e (x^2))^j /
      (quadratic a b c (x^2))^2 / (1-e*z^2)) z := by simpa only [conicResidual, ht'] using hF
  exact ⟨F,conic_terminal_pullback L w.eval m j hd hx hT hD hp hf⟩

/-- Real conic closure, including the ordinary center when its monomial
order is nonnegative. The rational backend uses real logs and arctangents. -/
theorem real_weighted_conic_terminal (w : Polynomial ℝ) (m j : ℤ) {a b c d e x : ℝ} (hd : d ≠ 0)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hT : quadratic a b c (x^2) ≠ 0) (hD : 0 < linear d e (x^2)) :
    ∃ F : ℝ → ℝ, HasDerivAt (fun v => F (conicParameter (fun u => Real.sqrt (linear d e (u^2))) v))
      (x^(2*m) * w.eval (x^2) * PowerExtension.real.pow (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : ℝ)) /
        quadratic a b c (x^2)^2) x :=
  conic_of_rational_integral InterpretationLaws.real (fun h => h.real_integral) w m j hd hx hT
    (InterpretationLaws.real.root_of_pos (u := linear d e (x^2)) hD).1 (Or.inl hD)

/-- The complex conic uses the actual principal radical; the rational
backend bases its logarithms at the transformed point. -/
theorem complex_weighted_conic_terminal (w : Polynomial ℂ) (m j : ℤ) {a b c d e x : ℂ} (hd : d ≠ 0)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hT : quadratic a b c (x^2) ≠ 0)
    (hD : FieldInterpretation.complex.rootDefined (linear d e (x^2)) 2)
    (hp : PowerExtension.complex.powDefined (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : ℂ))) :
    ∃ F : ℂ → ℂ, HasDerivAt (fun v => F (conicParameter (fun u => FieldInterpretation.complex.root (linear d e (u^2)) 2) v))
      (x^(2*m) * w.eval (x^2) * PowerExtension.complex.pow (linear d e (x^2)) (2⁻¹ + ((j-1 : ℤ) : ℂ)) /
        quadratic a b c (x^2)^2) x :=
  conic_of_rational_integral InterpretationLaws.complex (fun h => h.complex_integral) w m j hd hx hT hD hp

end
end OSR.RubiExtension.QuarticQuotients
