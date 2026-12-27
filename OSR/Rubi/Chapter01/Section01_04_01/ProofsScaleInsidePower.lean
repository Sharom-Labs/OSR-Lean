module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

/-!
# Substitutions `y = c/x` with the scale inside the power

Rubi 4.17.3.0 1.4.1 #69, #72, #74 and #75 take the constant `c` or `d` out of the powers in the new integral, for example `(c/y)^m = c^m/y^m`, for integer exponents or a positive constant.
The variants `ScaleInsidePower` keep it inside, and then only `c ≠ 0` or `d ≠ 0` is needed, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(c/y)^m` in place of `c^m/y^m` in the new integral: the only condition on `c` is `c ≠ 0`. -/
def rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution with
  id := rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "c") (.int 0)]
  description := "Rubi 4.17.3.0 1.4.1 #69, with the scale c inside the power, for every m and c" }

theorem rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower.conditions rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower.body rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower.result rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower.integrals rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower, rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "m" = m at hc hF ⊢
  have d0 := hc
  refine ⟨-c, fun v => -c * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  have y0 : c * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have y1 := pow_ne_zero 2 y0
  have e1 : c * (c * v⁻¹)⁻¹ = v := by field_simp
  simp only [e1]
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal c v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, y0, y1, not_false_eq_true, and_self]
  · field_simp

theorem rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower_holds_real : rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower_holds_complex : rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex

/-- `(d/y)^m` in place of `d^m/y^m` in the new integral: the only condition on `d` is `d ≠ 0`. -/
def rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution with
  id := rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 1.4.1 #72, with the scale d inside the power, for every m and d" }

theorem rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.conditions rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.body rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.result rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.integrals rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower, rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "m" = m, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  refine ⟨-d, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have y1 := pow_ne_zero 2 y0
  have e1 : d * (d * v⁻¹)⁻¹ = v := by field_simp
  simp only [e1]
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, y0, y1, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_real : rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_complex : rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex

/-- `(y/d)^(2 n)` in place of `y^(2 n)/d^(2 n)` in the new integral: the only condition on `d` is `d ≠ 0`. -/
def rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_04_01Rule074TrinomialPowerSubstitution with
  id := rubi01_04_01Rule074TrinomialPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "n")), .ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 1.4.1 #74, with the scale d inside the power, for every n and d" }

theorem rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower.conditions rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower.body rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower.result rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower.integrals rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower, rubi01_04_01Rule074TrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  refine ⟨-d, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := by simp only [hv, ne_eq, not_false_eq_true]
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have y1 := pow_ne_zero 2 y0
  have e2 : d⁻¹ * (d * v⁻¹) = v⁻¹ := inv_mul_cancel_left₀ d0 _
  have hk : P.powDefined v (-2 * n) := by simp only [hv]
  have hj : P.powDefined v (2 * n) := by
    have := L.pow_neg_defined hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2⟩ := L.pow_reciprocal J hj
  have z3 : P.pow v (-2 * n) = (P.pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact L.pow_neg hj
  have z4 : P.pow v⁻¹ (2 * n) = P.pow v (-2 * n) := z2.trans z3.symm
  simp only [e2, z4]
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, y1, z1, d0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower_holds_real : rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real .real

theorem rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower_holds_complex : rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule074TrinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex .complex

/-- `(d/y)^m` and `(y/d)^(2 n)` in place of `d^m/y^m` and `y^(2 n)/d^(2 n)` in the new integral: the only condition on `d` is `d ≠ 0`. -/
def rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution with
  id := rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "n")), .ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 1.4.1 #75, with the scale d inside the powers, for every m, n and d" }

theorem rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.conditions rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.body rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.result rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.integrals rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower, rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "m" = m, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, d0⟩ := hc
  refine ⟨-d, fun v => -d * (v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  have hx : P.powDefined v m := by simp only [hv]
  have v0 := L.pow.ne_zero _ _ hx
  have y0 : d * v⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero v0)
  have y1 := pow_ne_zero 2 y0
  have e1 : d * (d * v⁻¹)⁻¹ = v := by field_simp
  have e2 : d⁻¹ * (d * v⁻¹) = v⁻¹ := inv_mul_cancel_left₀ d0 _
  have hk : P.powDefined v (-2 * n) := by simp only [hv]
  have hj : P.powDefined v (2 * n) := by
    have := L.pow_neg_defined hk
    rwa [show -(-2 * n) = 2 * n by ring] at this
  obtain ⟨z1, z2⟩ := L.pow_reciprocal J hj
  have z3 : P.pow v (-2 * n) = (P.pow v (2 * n))⁻¹ := by
    rw [show -2 * n = -(2 * n) by ring]; exact L.pow_neg hj
  have z4 : P.pow v⁻¹ (2 * n) = P.pow v (-2 * n) := z2.trans z3.symm
  simp only [e1, e2, z4]
  refine ⟨⟨v0, hasStrictDerivAt_scaled_reciprocal d v0, mul_ne_zero (neg_ne_zero.2 d0) (inv_ne_zero (pow_ne_zero 2 v0))⟩, by ring, ?_, ?_⟩
  · simp only [hv, y0, y1, z1, d0, not_false_eq_true, and_self, or_true]
  · field_simp

theorem rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_real : rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real .real

theorem rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_complex : rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
