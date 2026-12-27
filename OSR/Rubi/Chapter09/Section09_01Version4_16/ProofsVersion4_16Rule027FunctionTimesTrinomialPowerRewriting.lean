module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules009To027
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter09.Section09_01Version4_16.ProofsVersion4_16Rules009To027ByRewriting -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 9.1List: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.conditions rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.body rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.result
        rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting]))
  have hp := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.int (.var "p")) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting]))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting]))
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by
      simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting]))
  simp only [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hq hp h0 hn hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p,
      env "u" = u at *
  obtain ⟨k, rfl⟩ := hp
  subst hn
  obtain ⟨⟨h1, h3⟩, h2⟩ := hF
  have hz := (L.alg.mul_int _ _ 2 h1).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hz
  rw [hz] at h2 ⊢
  generalize P.pow x n = y at *
  have e : a + b * y + c * y ^ (2 : ℤ) = c⁻¹ * (b * 2⁻¹ + c * y) ^ 2 := by
    field_simp; norm_cast; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * y ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * y) (2 * k) = ((b * 2⁻¹ + c * y) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * y) (2 * k) :=
    L.pow.defined_of_eq_add_int k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨h1, h7⟩, ?_, hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_real : rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex := rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_complex : rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts

end OSR.Rubi
