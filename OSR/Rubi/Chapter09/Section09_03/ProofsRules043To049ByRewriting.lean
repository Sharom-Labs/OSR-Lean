module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedLocallyConstantFactor
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: a locally constant factor taken out of the integral, over ℝ

With the absolute values of the new bases the formulas hold for both signs. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi09_03Rule043FunctionTimesBinomialPowerRewriting` over ℝ for both signs of the bases. -/
def rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule043FunctionTimesBinomialPowerRewriting with
  id := rubi09_03Rule043FunctionTimesBinomialPowerRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "b")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1)))))) (.var "p"))))]
  conditions := [.nint (.var "p"), .int (.fn "k" (.args [.var "p"])), .ne (.var "b") (.int 0)]
  offCutComplex := []}

noncomputable def rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm.heads rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule043FunctionTimesBinomialPowerRewritingAbsoluteValueForm, rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨hp, ⟨k0, k, hk⟩, b0⟩ := hc
    have split : ∀ v : ℝ, (PowerExtension.realWithHeads E).powDefined v (env "n") → (PowerExtension.realWithHeads E).powDefined v (-1 * env "n") ∧
        env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "n") =
          env "b" * (PowerExtension.realWithHeads E).pow v (env "n") * (1 + env "a" * (PowerExtension.realWithHeads E).pow v (-1 * env "n") * (env "b")⁻¹) := fun v h => by
      obtain ⟨h1, h2⟩ := L.pow_neg_eq_inv_pow h (e := -1 * env "n") (by ring)
      have := L.alg.ne_zero _ _ h
      refine ⟨h1, ?_⟩
      rw [h2]
      field_simp
      ring
    have hB : ∀ᶠ v in 𝓝 t, 1 + env "a" * (PowerExtension.realWithHeads E).pow v (-1 * env "n") * (env "b")⁻¹ ≠ 0 :=
      hF.mono fun v ⟨u1, x1, hu⟩ h => L.pow.ne_zero _ _ hu (by rw [(split v x1).2, h, mul_zero])
    have key := hasDerivAt_abs_product_pow_factor_zero (E := E) (U := fun v => env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "n"))
      (V := fun v => v) (W := fun v => 1 + env "a" * (PowerExtension.realWithHeads E).pow v (-1 * env "n") * (env "b")⁻¹)
      (Z := fun _ => 1) (a := env "b") (m := env "n") (n := 1) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
      ((hF.and hB).mono fun v ⟨⟨u1, x1, hu⟩, hb⟩ => ?_)
    · simp only [zero_mul, one_mul, pow_one_zero L, abs_one_real, mul_one, ← hk] at key
      obtain ⟨-, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      have w0 := hB.self_of_nhds
      obtain ⟨u1, x1, hu⟩ := hF.self_of_nhds
      have p2 := (split t x1).1
      refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
      all_goals
        repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real x1).1 _
          | exact pa _ w0 _
          | exact pa _ b0 _
          | exact k2
          | tauto
    · refine ⟨base_pos_real hp hu, (abs_pow_real x1).1, hb, one_ne_zero, ?_⟩
      simp only [abs_one, Real.one_rpow, Real.rpow_one, mul_one]
      rw [(split v x1).2, abs_mul, abs_mul, (abs_pow_real x1).2]⟩

/-- `U^p = |w|^(2 p) d^(-p)` for `d U = w²`. -/
theorem Section09_03.rpow_eq_abs_rpow_of_mul_eq_sq {E : HeadInterpretation ℝ} {U w d p : ℝ} (h : d * U = w ^ 2) (hd : d ≠ 0) (hU : (PowerExtension.realWithHeads E).powDefined U p) :
    w ≠ 0 ∧ U ^ p = |w| ^ (2 * p) * d ^ (-p) := by
  have U0 : U ≠ 0 := (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hU
  have w0 : w ≠ 0 := fun e => mul_ne_zero hd U0 (by rw [h, e]; ring)
  have hw : |w| ^ (2 * p) = (w ^ 2) ^ p := by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  refine ⟨w0, ?_⟩
  rw [hw, ← h]
  rcases hU with h1 | ⟨-, k, rfl⟩
  · have d0 : 0 < d := by
      have hp : 0 < d * U := h ▸ (by positivity : 0 < w ^ 2)
      exact (pos_iff_pos_of_mul_pos hp).2 h1
    rw [Real.mul_rpow d0.le h1.le, Real.rpow_neg d0.le]
    have := (Real.rpow_pos_of_pos d0 p).ne'
    field_simp
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow, zpow_neg]
    have := zpow_ne_zero k hd
    field_simp

/-- `rubi09_03Rule049FunctionTimesTrinomialPowerRewriting` over ℝ for both signs of the bases. -/
def rubi09_03Rule049FunctionTimesTrinomialPowerRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule049FunctionTimesTrinomialPowerRewriting with
  id := rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))))) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))))) (.app2 .mul (.int 2) (.var "p")))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .ne (.var "c") (.int 0)]
  offCutComplex := []}

noncomputable def rubi09_03Rule049FunctionTimesTrinomialPowerRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi09_03Rule049FunctionTimesTrinomialPowerRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule049FunctionTimesTrinomialPowerRewritingAbsoluteValueForm.heads rubi09_03Rule049FunctionTimesTrinomialPowerRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule049FunctionTimesTrinomialPowerRewritingAbsoluteValueForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule049FunctionTimesTrinomialPowerRewritingAbsoluteValueForm, rubi09_03Rule049FunctionTimesTrinomialPowerRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨h1, h2, c0⟩ := hc
    rw [h1] at hF ⊢
    have hd : 4 * env "c" ≠ 0 := mul_ne_zero four_ne_zero c0
    have hU : ∀ᶠ v in 𝓝 t, env "b" + 2 * env "c" * (PowerExtension.realWithHeads E).pow v (env "n") ≠ 0 ∧
        (env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "n") + env "c" * (PowerExtension.realWithHeads E).pow v (2 * env "n")) ^ env "p" =
          |env "b" + 2 * env "c" * (PowerExtension.realWithHeads E).pow v (env "n")| ^ (2 * env "p") * (4 * env "c") ^ (-env "p") :=
      hF.mono fun v hv => Section09_03.rpow_eq_abs_rpow_of_mul_eq_sq (E := E) (by
        rw [L.pow_two_mul hv.2.1.1]
        linear_combination -h2) hd hv.2.2
    have hc' : ∀ᶠ v in 𝓝 t,
        (env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "n") + env "c" * (PowerExtension.realWithHeads E).pow v (2 * env "n")) ^ env "p" *
          (|env "b" + 2 * env "c" * (PowerExtension.realWithHeads E).pow v (env "n")| ^ (2 * env "p"))⁻¹ = (4 * env "c") ^ (-env "p") :=
      hU.mono fun v ⟨w0, hv⟩ => by
        have := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * env "p")).ne'
        rw [hv]
        field_simp
    obtain ⟨w0, -⟩ := hU.self_of_nhds
    have hF := hF.self_of_nhds
    have ab := abs_defined_real (E := E) (v := env "b" + 2 * env "c" * (PowerExtension.realWithHeads E).pow t (env "n"))
    have pa := pow_defined_abs (E := E) w0 (2 * env "p")
    have n0 := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * env "p")).ne'
    refine ⟨by tauto, by tauto, (hasDerivAt_const t _).congr_of_eventuallyEq hc', ?_⟩
    exact (fun A B N hN => by field_simp : ∀ A B N : ℝ, N ≠ 0 → A * N⁻¹ * (B * N) = B * A) _ _ _ n0⟩

end

end OSR.Rubi
