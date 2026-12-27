module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.SubstitutionDomain

/-!
# The substitution `y = (a + b x)/(c + d x)` with the quotient inside the powers

Rubi 4.17.3.0 3.2.2 #10 and #11 write `f + g x = (b f - a g - (d f - c g) y)/(b - d y)` and take the denominator out of the powers, for integer exponents.
The variants `QuotientInsidePower` keep the quotient inside, and then nothing is asked of the exponents of the linear functions, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `((b f - a g - (d f - c g) y)/(b - d y))^m ((b h - a i - (d h - c i) y)/(b - d y))^q/(b - d y)^2` in place of `(b f - a g - (d f - c g) y)^m (b h - a i - (d h - c i) y)^q/(b - d y)^(m + q + 2)` in the new integral: no condition on `m` and `q`. -/
def rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower : CalculusRule := { rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with
  id := rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.id ++ "QuotientInsidePower"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) (.var "m")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i")))) (.var "x"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  description := "Rubi 4.17.3.0 3.2.2 #10, with the quotients inside the powers, for every m and q" }

theorem rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower.conditions rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower.body rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower.result rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower.integrals rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower, rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "A" = A, env "B" = B, env "m" = m, env "n" = n, env "p" = p, env "h" = l, env "i" = j, env "q" = q at hc hF ⊢
  have h0 := hc
  refine ⟨b * c + -1 * a * d, fun v => (b * c + -(a * d)) * ((c + d * v) ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v h
  have hv : c + d * v ≠ 0 := h.2.1.1.1
  have h0' : b * c + -(a * d) ≠ 0 := by simpa using h0
  have hD : b + -1 * d * ((a + b * v) * (c + d * v)⁻¹) = (b * c + -1 * a * d) * (c + d * v)⁻¹ := by
    field_simp
    ring
  have hD0 : (b * c + -1 * a * d) * (c + d * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hv)
  have eq1 : (b * f + -1 * a * g + -1 * (d * f + -1 * c * g) * ((a + b * v) * (c + d * v)⁻¹)) * (b + -1 * d * ((a + b * v) * (c + d * v)⁻¹))⁻¹ = f + g * v := by
    rw [hD, show b * f + -1 * a * g + -1 * (d * f + -1 * c * g) * ((a + b * v) * (c + d * v)⁻¹) = (b * c + -1 * a * d) * (f + g * v) * (c + d * v)⁻¹ by field_simp; ring]
    field_simp
  have eq2 : (b * l + -1 * a * j + -1 * (d * l + -1 * c * j) * ((a + b * v) * (c + d * v)⁻¹)) * (b + -1 * d * ((a + b * v) * (c + d * v)⁻¹))⁻¹ = l + j * v := by
    rw [hD, show b * l + -1 * a * j + -1 * (d * l + -1 * c * j) * ((a + b * v) * (c + d * v)⁻¹) = (b * c + -1 * a * d) * (l + j * v) * (c + d * v)⁻¹ by field_simp; ring]
    field_simp
  rw [eq1, eq2, hD]
  refine ⟨⟨hv, hasStrictDerivAt_linear_div_linear a b hv, mul_ne_zero h0' (inv_ne_zero (pow_ne_zero 2 hv))⟩, ?_, ?_, ?_⟩
  · tauto
  · have := pow_ne_zero 2 hD0
    tauto
  · rw [show b * c + -(a * d) = b * c + -1 * a * d by ring]
    generalize b * c + -1 * a * d = D at h0 ⊢
    generalize P.pow (A + _) p = T
    generalize c + d * v = V at hv ⊢
    field_simp

theorem rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower_holds_real : rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower.HoldsForAllExponents .real := rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower_holds_complex : rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionQuotientInsidePower_holds_of_laws InterpretationLaws.complex

/-- `((b f - a g - (d f - c g) y)/(b - d y))^m ((b h - a i - (d h - c i) y)/(b - d y))^q/(b - d y)^2` in place of `(b f - a g - (d f - c g) y)^m (b h - a i - (d h - c i) y)^q/(b - d y)^(m + q + 2)` in the new integral: no condition on `m` and `q`. -/
def rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower : CalculusRule := { rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution with
  id := rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.id ++ "QuotientInsidePower"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) (.var "m")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i")))) (.var "x"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int (-1)))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .int (.var "n"), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  description := "Rubi 4.17.3.0 3.2.2 #11, with the quotients inside the powers, for every m and q" }

theorem rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower.conditions rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower.body rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower.result rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower.integrals rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower, rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "A" = A, env "B" = B, env "m" = m, env "n" = n, env "p" = p, env "h" = l, env "i" = j, env "q" = q, env "mn" = mn at hc hF ⊢
  obtain ⟨hs, ⟨k, hk⟩, h0⟩ := hc
  simp only [mul_pow_mul_pow_eq_ratio_pow_int L.pow hk hs] at hF ⊢
  refine ⟨b * c + -1 * a * d, fun v => (b * c + -(a * d)) * ((c + d * v) ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v h
  have hv : c + d * v ≠ 0 := L.pow.ne_zero _ _ h.2.1.1.2
  have hu : a + b * v ≠ 0 := L.pow.ne_zero _ _ h.2.1.1.1
  have hy : P.powDefined ((a + b * v) * (c + d * v)⁻¹) n := hk ▸ L.pow.int_defined _ _ (mul_ne_zero hu (inv_ne_zero hv))
  have h0' : b * c + -(a * d) ≠ 0 := by simpa using h0
  have hD : b + -1 * d * ((a + b * v) * (c + d * v)⁻¹) = (b * c + -1 * a * d) * (c + d * v)⁻¹ := by
    field_simp
    ring
  have hD0 : (b * c + -1 * a * d) * (c + d * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hv)
  have eq1 : (b * f + -1 * a * g + -1 * (d * f + -1 * c * g) * ((a + b * v) * (c + d * v)⁻¹)) * (b + -1 * d * ((a + b * v) * (c + d * v)⁻¹))⁻¹ = f + g * v := by
    rw [hD, show b * f + -1 * a * g + -1 * (d * f + -1 * c * g) * ((a + b * v) * (c + d * v)⁻¹) = (b * c + -1 * a * d) * (f + g * v) * (c + d * v)⁻¹ by field_simp; ring]
    field_simp
  have eq2 : (b * l + -1 * a * j + -1 * (d * l + -1 * c * j) * ((a + b * v) * (c + d * v)⁻¹)) * (b + -1 * d * ((a + b * v) * (c + d * v)⁻¹))⁻¹ = l + j * v := by
    rw [hD, show b * l + -1 * a * j + -1 * (d * l + -1 * c * j) * ((a + b * v) * (c + d * v)⁻¹) = (b * c + -1 * a * d) * (l + j * v) * (c + d * v)⁻¹ by field_simp; ring]
    field_simp
  rw [eq1, eq2, hD]
  refine ⟨⟨hv, hasStrictDerivAt_linear_div_linear a b hv, mul_ne_zero h0' (inv_ne_zero (pow_ne_zero 2 hv))⟩, ?_, ?_, ?_⟩
  · tauto
  · have := pow_ne_zero 2 hD0
    tauto
  · rw [show b * c + -(a * d) = b * c + -1 * a * d by ring]
    generalize b * c + -1 * a * d = D at h0 ⊢
    generalize P.pow (A + _) p = T
    generalize c + d * v = V at hv ⊢
    field_simp

theorem rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower_holds_real : rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower.HoldsForAllExponents .real := rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower_holds_complex : rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionQuotientInsidePower_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
