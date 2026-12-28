module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.IntegerLiterals

@[expose] public noncomputable section

/-! # Reciprocal sine and cosecant factors over the reals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] OSR.Toolkit.intValue_real_neg_one

/-- 4.1.2.3 #28: the prefactor `(g csc)ᵖ (g sin)ᵖ` is locally constant. -/
def rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains : CalculusRule :=
  { rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:28"
    conditions := [] }

theorem rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains_holds_real : rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains.HoldsForAllExponents .real := by
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains.conditions
    rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains.body rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains.result
      rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains.integrals
  intro env _ t hF
  simp [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains,
    rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hd, h1, h2⟩, -, h3⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (g * (FieldInterpretation.real.sin (e + f * x))⁻¹) p :=
    hd.mono fun x h => Section04.real_powDefined_mul_inv h
  refine ⟨⟨⟨⟨h1, h2⟩, h1, h3⟩, ⟨h1, hn⟩, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨⟨h1, hn⟩, hd⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hd.self_of_nhds hn.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (g * FieldInterpretation.real.sin _) p)] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExtension.real.pow (g * (FieldInterpretation.real.sin (e + f * t))⁻¹) p = W at n1 ⊢
  rw [PowerDerivativeLaws.real.pow_neg_one]

  field_simp

/-- 4.1.2.3 #34: the prefactor `(g csc)ᵖ (g sin)ᵖ` is locally constant. -/
def rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains : CalculusRule :=
  { rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting with
    id := "integration.rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:34"
    conditions := [] }

theorem rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains_holds_real : rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains.HoldsForAllExponents .real := by
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains.conditions
    rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains.body rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains.result
      rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains.integrals
  intro env _ t hF
  simp [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains,
    rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨h1, hd⟩, h2⟩, h3⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (g * FieldInterpretation.real.sin (e + f * x)) p := hd.mono
    fun x h => by simpa using Section04.real_powDefined_mul_inv h
  refine ⟨⟨⟨h2, h3⟩, hn, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨⟨h1, hd⟩, hn⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hn.self_of_nhds hd.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (g * FieldInterpretation.real.sin _) p)] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExtension.real.pow (g * FieldInterpretation.real.sin (e + f * t)) p = W at n1 ⊢
  rw [PowerDerivativeLaws.real.pow_neg_one]

  field_simp

/-- A determinant-zero instance with both weights integral. The negative sine and
cosecant are permitted at integral order, including in the residual integrand. -/
noncomputable def sineCosecantRealSample (s : String) : ℝ :=
  if s = "e" then -(Real.pi / 2) else if s = "f" || s = "b" || s = "d" then 0 else 1

theorem rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains_instance :
    let r := rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains
    ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update sineCosecantRealSample "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by simp⟩
  simp [sineCosecantRealSample, rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewritingWithWrittenDomains,
    rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, RealFunctions.csc,
    PowerExtension.real, Real.sin_neg, Real.sin_pi_div_two, h]

theorem rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains_instance :
    let r := rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains
    ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update sineCosecantRealSample "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by simp⟩
  simp [sineCosecantRealSample, rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewritingWithWrittenDomains,
    rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, RealFunctions.csc,
    PowerExtension.real, Real.sin_neg, Real.sin_pi_div_two, h]

end OSR.Rubi
