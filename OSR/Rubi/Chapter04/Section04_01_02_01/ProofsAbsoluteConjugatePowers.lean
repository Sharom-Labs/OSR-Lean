module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedLocallyConstantFactor
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Real conjugate-power rewriting using absolute values in the residual. -/
def rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingAbsoluteValueForm : CalculusRule :=
  let R := rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting
  let θ := (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
  let B := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin θ)))
  let H := (.app2 .mul (.pow (.app1 .abs (.app1 .cos θ)) (.app2 .mul (.int 2) (.var "m")))
    (.pow (.app1 .abs B) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))))
  { R with
    id := "integration.rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingAbsoluteValueForm"
    conditions := R.conditions.drop 1
    offCutComplex := []
    result := .app2 .mul (.app2 .mul R.body (.pow H (.int (-1)))) (.var "I1")
    integrals := [("I1", H)]
    description := "Real sine conjugate powers with absolute values in the residual" }

/-- Instance: `a=b=c=f=1`, `d=-1`, `e=x=0`, `m=1/4`, and `n=1/3`. -/
theorem rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingAbsoluteValueForm_holds_real :
    rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  have L := InterpretationLaws.real
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  simp only [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingAbsoluteValueForm, rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting, List.drop_succ_cons, List.drop_zero] at hc h0 ⊢
  slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting] at hc h0 ⊢
  simp only [real_interpretation_abs_eq, real_abs_defined, true_and, and_true, L.pow.pow_neg_one] at h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *

  obtain ⟨h1, h2, _, ha, _, hc, _⟩ := hc
  let S := fun x => FieldInterpretation.real.sin (e + f * x)
  let C := fun x => FieldInterpretation.real.cos (e + f * x)
  let A := fun x => a + b * S x
  let B := fun x => c + d * S x
  have hS : ContinuousAt S t := (Real.continuous_sin.comp (by fun_prop : Continuous (fun x : ℝ => e + f*x))).continuousAt
  have hprod (x : ℝ) : A x * B x = (a * c) * (C x) ^ 2 := by
    have h3 : a * c + b * d = 0 := mul_left_cancel₀ ha (by linear_combination c * h2 + b * h1)
    dsimp [A, B]
    linear_combination S x * h1 + S x ^ 2 * h3 - a * c * L.fn.sq (e + f * x)
  obtain ⟨K, hK⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := A) ((hS.const_mul b).const_add a) h0.1
  obtain ⟨M, hM⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := B) ((hS.const_mul d).const_add c) h0.2
  refine ⟨K * M * |a * c| ^ m, (hK.and hM).mono fun x ⟨⟨hA, hKA⟩, ⟨hB, hMB⟩⟩ hx => ?_⟩
  have hC : C x ≠ 0 := fun h => mul_ne_zero hA hB (by simp [hprod, h])
  have hCpos := abs_pos.2 hC
  have hBpos := abs_pos.2 hB
  have hQ : |C x| ^ (2 * m) * |B x| ^ (n + -1 * m) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hCpos _).ne' (Real.rpow_pos_of_pos hBpos _).ne'
  have hD : PowerExtension.real.powDefined |C x| (2 * m) ∧ PowerExtension.real.powDefined |B x| (n + -1 * m) :=
    ⟨.inl hCpos, .inl hBpos⟩
  have hpower : |A x| ^ m * |B x| ^ m = |a * c| ^ m * |C x| ^ (2 * m) := by
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, hprod, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_pow, ← Real.rpow_natCast_mul (abs_nonneg _)]; norm_num
  have hvalue : (K * M * |a*c| ^ m) * (|C x| ^ (2*m) * |B x| ^ (n + -1*m)) = A x ^ m * B x ^ n := by
    rw [hKA, hMB, ← mul_assoc, mul_assoc (K * M), ← hpower,
      show n + -1*m = n - m by ring, Real.rpow_sub hBpos]
    have hz := (Real.rpow_pos_of_pos hBpos m).ne'
    field_simp
  refine ⟨hD, ⟨hx, hD, hQ⟩, ?_, hvalue⟩
  change A x ^ m * B x ^ n * (|C x| ^ (2*m) * |B x| ^ (n + -1*m))⁻¹ = _
  rw [← hvalue, mul_assoc, mul_inv_cancel₀ hQ, mul_one]

end OSR.Rubi
