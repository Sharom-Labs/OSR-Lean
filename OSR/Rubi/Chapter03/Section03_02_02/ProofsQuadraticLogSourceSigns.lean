module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.ProofsRules018To019OfQuadraticPowerByRewriting
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.SubstitutionDomain

@[expose] public noncomputable section

/-! # Real quadratic powers with a source-forced affine sign chart -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors : CalculusRule :=
  { rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate with
    id := "integration.rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:16"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "h"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
      .nint (.var "m"), .nint (.var "p"),
      .gt (.var "b") (.int 0), .gt (.var "d") (.int 0), .gt (.var "h") (.int 0),
      .gt (.int 0) (.app2 .mul (.app2 .mul (.var "B") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d"))))),
      .ge (.int 0) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "n"))))))] }

/-- A real logarithm chart can force both written affine factors positive
without any integrality requirement on the quadratic order. -/
theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors_holds_real :
    rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors.HoldsForAllExponents .real := by
  have L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors, rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hf, hg, hm, hp, hb, hd, hh, hslope, hbound⟩ := hc
  obtain ⟨hQ, ⟨⟨hV₀, hR⟩, hlog⟩, hW⟩ := hF
  let U := env "a" + env "b" * x
  let V := env "c" + env "d" * x
  let Q := env "f" + env "g" * x + env "h" * x ^ (2 : ℕ)
  let D := env "b" * env "c" - env "a" * env "d"
  let u := U * V⁻¹
  let u₀ := env "b" * (env "d")⁻¹
  have hfac : env "b" * env "d" * Q = env "h" * U * V := by
    dsimp [Q, U, V]; linear_combination hf + x * hg
  have hQ' : 0 < Q := hQ.resolve_right fun h => hm h.2
  have hW' : 0 < env "A" + env "B" * Real.log (env "e" * u ^ env "n") := hW.resolve_right fun h => hp h.2
  have hUV : 0 < U * V := by
    have he := mul_pos (mul_pos hb hd) hQ'
    rw [hfac, mul_assoc] at he
    exact pos_of_mul_pos_right he hh.le
  have hu : 0 < u := by
    have hx : u = (U * V) * (V⁻¹ * V⁻¹) := by dsimp [u]; field_simp
    rw [hx]
    exact mul_pos hUV (mul_self_pos.2 (inv_ne_zero hV₀))
  have hu₀ : 0 < u₀ := mul_pos hb (inv_pos.mpr hd)
  have he : 0 < env "e" := pos_of_mul_pos_left hlog (Real.rpow_pos_of_pos hu _).le
  have hV : 0 < V := by
    by_contra! hnV
    have hn : V < 0 := lt_of_le_of_ne hnV hV₀
    have hline : u - u₀ = -D * (env "d" * V)⁻¹ := by
      rw [mul_inv_rev]
      change U * V⁻¹ - env "b" * (env "d")⁻¹ = -D * (V⁻¹ * (env "d")⁻¹)
      have hV₀' : V ≠ 0 := hV₀
      have hd₀ : env "d" ≠ 0 := ne_of_gt hd
      field_simp [hV₀', hd₀]
      dsimp [D, U, V]; ring
    change env "B" * env "n" * (env "b" * env "c" + -1 * (env "a" * env "d")) < 0 at hslope
    have hmul : (env "B" * env "n") * (u - u₀) < 0 := by
      rw [hline]
      rw [show env "B" * env "n" * (-D * (env "d" * V)⁻¹) =
        (-(env "B" * env "n" * D)) * (env "d" * V)⁻¹ by ring]
      exact mul_neg_of_pos_of_neg (neg_pos.mpr (show env "B" * env "n" * D < 0 by simpa [D, sub_eq_add_neg] using hslope))
        (inv_lt_zero.mpr (mul_neg_of_pos_of_neg hd hn))
    have hmono : (env "B" * env "n") * (Real.log u - Real.log u₀) < 0 := by
      rcases mul_neg_iff.mp hmul with h | h
      · exact mul_neg_of_pos_of_neg h.1 (sub_neg.mpr (Real.log_lt_log hu (sub_neg.mp h.2)))
      · exact mul_neg_of_neg_of_pos h.1 (sub_pos.mpr (Real.log_lt_log hu₀ (sub_pos.mp h.2)))
    have hlogeq (v : ℝ) (hv : 0 < v) : Real.log (env "e" * v ^ env "n") =
        Real.log (env "e") + env "n" * Real.log v := by
      rw [Real.log_mul he.ne' (Real.rpow_pos_of_pos hv _).ne', Real.log_rpow hv]
    have hB₀ : env "A" + env "B" * Real.log (env "e" * u₀ ^ env "n") ≤ 0 :=
      hbound.2.elim le_of_lt (fun h => le_of_eq h.symm)
    rw [hlogeq u hu] at hW'
    rw [hlogeq u₀ hu₀] at hB₀
    linarith only [hB₀, hW', show env "B" * (Real.log (env "e") + env "n" * Real.log u) -
        env "B" * (Real.log (env "e") + env "n" * Real.log u₀) < 0 by linear_combination hmono]
  have hU : 0 < U := pos_of_mul_pos_left hUV hV.le
  have hbd := mul_ne_zero (Real.rpow_pos_of_pos hb (env "m")).ne' (Real.rpow_pos_of_pos hd (env "m")).ne'
  have hP := congrArg (fun r : ℝ => r ^ env "m") hfac
  rw [Real.mul_rpow (mul_pos hb hd).le hQ'.le, Real.mul_rpow hb.le hd.le,
    Real.mul_rpow (mul_pos hh hU).le hV.le, Real.mul_rpow hh.le hU.le] at hP
  simp only [assignmentWithIntegrals, exprValue, ite_false, String.reduceEq, ite_true,
    Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Int.reduceNeg, zpow_neg, zpow_one]
  refine ⟨⟨⟨.inl hU, .inl hV⟩, ⟨⟨hV₀, hR⟩, hlog⟩, hW⟩,
    ⟨.inl hh, ⟨.inl hb, .inl hd⟩, hbd⟩, ?_⟩
  generalize PowerExtension.real.pow (env "A" + env "B" * FieldInterpretation.real.ln
    (env "e" * PowerExtension.real.pow u (env "n"))) (env "p") = T
  symm
  change Q ^ env "m" * T = env "h" ^ env "m" * ((env "b" ^ env "m") * (env "d" ^ env "m"))⁻¹ *
    (U ^ env "m" * V ^ env "m" * T)
  rw [← eq_inv_mul_iff_mul_eq₀ hbd] at hP
  rw [hP]
  ring

/-- The source `sqrt((x+1)(x+2)) sqrt(-log((x+1)/(x+2)))` is defined at zero.
The first square root alone also has a negative-affine branch, which the logarithm excludes. -/
theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors_instance_real :
    let env : String → ℝ := fun v => if v = "x" ∨ v = "A" then 0 else if v = "B" then -1
      else if v = "c" ∨ v = "f" then 2 else if v = "g" then 3
      else if v = "p" ∨ v = "m" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors.conditions ∧
      TermIsDefined .real .real env rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors.body := by
  have hhalf (k : ℤ) : ¬ (1 : ℝ) / 2 = k := by
    intro hk
    have h : (2 : ℝ) * k = 1 := by linarith
    have hi : 2 * k = 1 := by exact_mod_cast h
    omega
  have hlog : Real.log (2⁻¹ : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingWithSourcePositiveFactors,
    rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewritingNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, hhalf, hlog, Real.one_rpow, Real.rpow_one, Real.rpow_two]
  simpa only [one_div] using hlog

end OSR.Rubi
