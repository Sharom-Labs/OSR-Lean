module

public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule007LinearPowerTimesTwoQuadraticPowersRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule019XPowerTimesTwoQuadraticPowersRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.QuadraticPowers

@[expose] public section

/-! # Transferring a common powered factor on its real domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_power_transfer {l r n u m p : ℝ} (h : l * r = n * u)
    (hm : (∃ j : ℤ, m = j) ∨ ¬ (∃ j : ℤ, p = j))
    (hl : PowerExtension.real.powDefined l m) (hr : PowerExtension.real.powDefined r m)
    (hu : PowerExtension.real.powDefined u p) :
    PowerExtension.real.powDefined n m ∧ PowerExtension.real.powDefined u (m + p) ∧
      PowerExtension.real.pow n m * PowerExtension.real.pow u (m + p) =
        PowerExtension.real.pow l m * PowerExtension.real.pow r m * PowerExtension.real.pow u p := by
  rcases hm with ⟨j, rfl⟩ | hp
  · exact pow_mul_pow_transfer_between_factors PowerDerivativeLaws.real h hl hr hu
  by_cases hm : ∃ j : ℤ, m = j
  · obtain ⟨j, rfl⟩ := hm
    exact pow_mul_pow_transfer_between_factors PowerDerivativeLaws.real h hl hr hu
  have pos {x y : ℝ} (hx : PowerExtension.real.powDefined x y) (hy : ¬ ∃ j : ℤ, y = j) : 0 < x :=
    hx.elim id fun h => False.elim (hy h.2)
  have hl0 := pos hl hm
  have hr0 := pos hr hm
  have hu0 := pos hu hp
  have hn0 := pos_of_mul_pos_left (h ▸ mul_pos hl0 hr0) hu0.le
  refine ⟨.inl hn0, .inl hu0, ?_⟩
  change n ^ m * u ^ (m + p) = l ^ m * r ^ m * u ^ p
  rw [Real.rpow_add hu0, ← mul_assoc, ← Real.mul_rpow hn0.le hu0.le, ← h,
    Real.mul_rpow hl0.le hr0.le]

/-- A nonintegral order of the retained power already forces its real base to be positive. -/
def rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate with
  id := "integration.rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:5"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.nint (.var "p")),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.conditions
      rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.body
      rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.result rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.integrals
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain, rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, hm, ha, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : ℝ) (h₁ : PowerExtension.real.powDefined (g + h * x) m) (h₂ : PowerExtension.real.powDefined (d + e * x + f * x ^ 2) m)
      (h₃ : PowerExtension.real.powDefined (a + b * x + c * x ^ 2) p) :=
    real_power_transfer (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) (hm.imp (fun ⟨j, hj⟩ => ⟨j, (FieldInterpretation.real.toInt?_eq _ _).1 hj⟩)
      (fun h ⟨j, hj⟩ => h j ((FieldInterpretation.real.toInt?_eq _ _).2 hj))) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

/-- A nonintegral order of the retained power already forces its real base to be positive. -/
def rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:6"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "e")) (.var "g")) (.var "h"))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.nint (.var "p")),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.conditions
      rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.body
      rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.result rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.integrals
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain, rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, hm, ha, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : ℝ) (h₁ : PowerExtension.real.powDefined (g + h * x) m) (h₂ : PowerExtension.real.powDefined (d + e * x + f * x ^ 2) m)
      (h₃ : PowerExtension.real.powDefined (a + c * x ^ 2) p) :=
    real_power_transfer (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) (hm.imp (fun ⟨j, hj⟩ => ⟨j, (FieldInterpretation.real.toInt?_eq _ _).1 hj⟩)
      (fun h ⟨j, hj⟩ => h j ((FieldInterpretation.real.toInt?_eq _ _).2 hj))) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

/-- A nonintegral order of the retained power already forces its real base to be positive. -/
def rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.nint (.var "p")),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.conditions
      rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.body
      rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.result rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.integrals
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, hm, ha, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : ℝ) (h₁ : PowerExtension.real.powDefined (g + h * x) m) (h₂ : PowerExtension.real.powDefined (d + f * x ^ 2) m)
      (h₃ : PowerExtension.real.powDefined (a + b * x + c * x ^ 2) p) :=
    real_power_transfer (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := b) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) (hm.imp (fun ⟨j, hj⟩ => ⟨j, (FieldInterpretation.real.toInt?_eq _ _).1 hj⟩)
      (fun h ⟨j, hj⟩ => h j ((FieldInterpretation.real.toInt?_eq _ _).2 hj))) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

/-- A nonintegral order of the retained power already forces its real base to be positive. -/
def rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate with
  id := "integration.rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.nint (.var "p")),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain.conditions
      rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain.body
      rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain.result rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain.integrals
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain, rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, hm, ha, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : ℝ) (h₁ : PowerExtension.real.powDefined (g + h * x) m) (h₂ : PowerExtension.real.powDefined (d + f * x ^ 2) m)
      (h₃ : PowerExtension.real.powDefined (a + c * x ^ 2) p) :=
    real_power_transfer (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := 0) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) (hm.imp (fun ⟨j, hj⟩ => ⟨j, (FieldInterpretation.real.toInt?_eq _ _).1 hj⟩)
      (fun h ⟨j, hj⟩ => h j ((FieldInterpretation.real.toInt?_eq _ _).2 hj))) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

/-- A nonintegral order of the retained power already forces its real base to be positive. -/
def rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate with
  id := "integration.rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:9"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "f"))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.nint (.var "q")),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.conditions
      rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.body
      rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.result rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.integrals
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain, rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, hm, he, hf⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : ℝ) (h₁ : PowerExtension.real.powDefined x p) (h₂ : PowerExtension.real.powDefined (a + b * x + c * x ^ 2) p)
      (h₃ : PowerExtension.real.powDefined (e * x + f * x ^ 2) q) :=
    real_power_transfer (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) (hm.imp (fun ⟨j, hj⟩ => ⟨j, (FieldInterpretation.real.toInt?_eq _ _).1 hj⟩)
      (fun h ⟨j, hj⟩ => h j ((FieldInterpretation.real.toInt?_eq _ _).2 hj))) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

/-- A nonintegral order of the retained power already forces its real base to be positive. -/
def rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:10"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "f") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.nint (.var "q")),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.conditions
      rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.body
      rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.result rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.integrals
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, hm, he, hf⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : ℝ) (h₁ : PowerExtension.real.powDefined x p) (h₂ : PowerExtension.real.powDefined (a + c * x ^ 2) p)
      (h₃ : PowerExtension.real.powDefined (e * x + f * x ^ 2) q) :=
    real_power_transfer (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) (hm.imp (fun ⟨j, hj⟩ => ⟨j, (FieldInterpretation.real.toInt?_eq _ _).1 hj⟩)
      (fun h ⟨j, hj⟩ => h j ((FieldInterpretation.real.toInt?_eq _ _).2 hj))) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain_instance_real :
    let env : String → ℝ := fun v => if v = "m" ∨ v = "p" then 1 / 2 else if v = "c" ∨ v = "f" then -1 else if v = "b" ∨ v = "e" then 0 else 1
    (∀ c ∈ rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.body := by
  norm_num [rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain, rubi01_02_01_05Rule007LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, one_half_ne_int]

theorem rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain_instance_real :
    let env : String → ℝ := fun v => if v = "m" ∨ v = "p" then 1 / 2 else if v = "c" ∨ v = "f" then -1 else if v = "b" ∨ v = "e" then 0 else 1
    (∀ c ∈ rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.body := by
  norm_num [rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain, rubi01_02_01_05Rule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, one_half_ne_int]

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain_instance_real :
    let env : String → ℝ := fun v => if v = "m" ∨ v = "p" then 1 / 2 else if v = "c" ∨ v = "f" then -1 else if v = "b" ∨ v = "e" then 0 else 1
    (∀ c ∈ rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.body := by
  norm_num [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, one_half_ne_int]

theorem rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain_instance_real :
    let env : String → ℝ := fun v => if v = "m" ∨ v = "p" then 1 / 2 else if v = "c" ∨ v = "f" then -1 else if v = "b" ∨ v = "e" then 0 else 1
    (∀ c ∈ rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain.body := by
  norm_num [rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingOnSourcePowerDomain, rubi01_02_01_05Rule010LinearPowerTimesTwoQuadraticBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, one_half_ne_int]

theorem rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain_instance_real :
    let env : String → ℝ := fun v => if v = "p" ∨ v = "q" then 1 / 2 else if v = "b" then 2 else 1
    (∀ c ∈ rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain.body := by
  norm_num [rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingOnSourcePowerDomain, rubi01_02_01_05Rule019XPowerTimesTwoQuadraticPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, one_half_ne_int]

theorem rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain_instance_real :
    let env : String → ℝ := fun v => if v = "p" ∨ v = "q" then 1 / 2 else if v = "a" then 4 else if v = "e" then 2 else if v = "c" then -1 else 1
    (∀ c ∈ rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain.body := by
  norm_num [rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingOnSourcePowerDomain, rubi01_02_01_05Rule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_two, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, one_half_ne_int]

end OSR.Rubi
