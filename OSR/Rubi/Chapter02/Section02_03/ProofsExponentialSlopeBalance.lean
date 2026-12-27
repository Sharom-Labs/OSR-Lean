module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules051To077
public import OSR.Toolkit.BasePowers
import OSR.Rubi.Chapter02.Section02_03.Lemmas
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Absorb an exponential factor when its slope balances the powered sum -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written slope divisor and the cancelling logarithmic slopes suffice over the reals. -/
def rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance : CalculusRule := { rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate with
  id := "integration.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:54"
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "p")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G")))) (.int 0),
    .ne (.var "d") (.int 0)] }

theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (X : PowEqExpMulLnLaw I P) (S : TrigAndExpLaws I)
    (scale : ∀ {w u p}, I.lt 0 w → P.powDefined u p →
      P.powDefined (w * u) p ∧ P.pow (w * u) p = P.pow w p * P.pow u p)
    (pos : ∀ f q, I.lnDefined f → I.lt 0 (P.pow f q))
    (compose : ∀ f q p, I.lnDefined f → P.pow f (q * p) = P.pow (P.pow f q) p)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance.conditions
      rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance.body
      rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance.result rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance, rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "H" = H, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "p" = p, env "r" = r, env
    "s" = s, env "t" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hLF, hLG⟩, hr⟩, hd⟩ := hcs
  obtain ⟨⟨hG, hH⟩, hF, hA⟩ := hF
  obtain ⟨-, hY, -, -⟩ := (laws F).1 hLF
  have e1 (s : 𝕜) : P.pow F (-s) = (P.pow F s)⁻¹ := by
    rw [X _ _ hLF, X _ _ hLF, neg_mul, S.exp_neg]
  have normalized (s : 𝕜) (hs : P.powDefined (a + b * P.pow F s) p) :
      P.powDefined (b + a * P.pow F (-s)) p ∧
      P.pow (b + a * P.pow F (-s)) p = P.pow F (-s * p) * P.pow (a + b * P.pow F s) p := by
    rw [compose _ _ _ hLF]
    have hsc := scale (pos F (-s) hLF) hs
    have hnorm : b + a * P.pow F (-s) = P.pow F (-s) * (a + b * P.pow F s) := by
      rw [e1]
      field_simp
      linear_combination -b * mul_inv_cancel₀ (hY s)
    exact hnorm.symm ▸ hsc
  refine ⟨⟨hH, hF.mono fun x h => (laws F).2 _ h, hA.mono fun x h => (normalized _ h).1⟩, fun Φ h1 => ⟨⟨Or.inl hd, ?_⟩, ?_⟩⟩
  · rcases rigid G (fun v => h * (f + g * v)) t (by fun_prop) hG with h2 | h2
    · exact h2.2 _
    · have h3 : h * g = 0 := ((Toolkit.hasDerivAt_const_add_mul_variable f g t).const_mul h).unique
        ((hasDerivAt_const t _).congr_of_eventuallyEq h2)
      have h4 : (f + -(c * g * d⁻¹)) * h = h * (f + g * t) := by
        linear_combination (-(c * d⁻¹) - t) * h3
      exact h4 ▸ hG.self_of_nhds
  · refine (h1.const_mul _).congr_deriv ?_
    have h5 : h * (f + g * t) = (f + -(c * g * d⁻¹)) * h + g * h * (c + d * t) * d⁻¹ := by
      field_simp
      ring
    have h6 : g * h * (c + d * t) * d⁻¹ * I.ln G = -(e * (c + d * t)) * p * I.ln F := by
      field_simp
      linear_combination (c + d * t) * hr
    rw [h5, ((laws F).1 hLF).2.2.2 G hLG _ _ _ h6, (normalized _ hA.self_of_nhds).2]
    ring

theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance_holds_real : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance.HoldsForAllExponents .real :=
  rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingWithSlopeBalance_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    PowEqExpMulLnLaw.real TrigAndExpLaws.real (by
      intro w u p hw hu
      change 0 < w at hw
      rcases hu with hu | ⟨hu, k, rfl⟩
      · exact ⟨.inl (mul_pos hw hu), Real.mul_rpow hw.le hu.le⟩
      · refine ⟨.inr ⟨mul_ne_zero hw.ne' hu, k, rfl⟩, ?_⟩
        change (w * u) ^ (k : ℝ) = w ^ (k : ℝ) * u ^ (k : ℝ)
        simp only [Real.rpow_intCast, mul_zpow])
    (fun f q hf => Real.rpow_pos_of_pos hf q)
    (fun f q p hf => (Real.rpow_mul (le_of_lt hf) q p))
    Section02_03.real_powDefined_forall_or_exponent_eventually_constant Section02_03.real_exponential_base_laws

end OSR.Rubi
