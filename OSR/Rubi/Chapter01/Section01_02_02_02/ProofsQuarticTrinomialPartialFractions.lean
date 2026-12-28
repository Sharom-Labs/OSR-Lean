module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules032To033AndUnreleasedRule027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch

@[expose] public section
noncomputable section

/-! # Partial fractions for a quartic trinomial denominator

The stationary discriminant root `s` satisfies `s² = b² - 4*a*c`.
The product of the two written factors `b/2 ± s/2 + c*x²` is `c*Q`,
where `Q` is the source quartic. Since `c ≠ 0` is retained and `Q` is a
source denominator, each residual denominator is nonzero. The power of
`d*x` changes by the integer shift `-2`; its definition on the source
already gives the nonzero base needed for that shift.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The partial fractions need only their written root and nonzero factors. -/
def rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots : CalculusRule := { rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :

      ReductionHoldsForAllExponents I P "x"
      rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots.conditions
      rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots.body
      rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots.result
      rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots,
    rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H5, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H6, H7⟩ := hF
  have hD := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  have hp1 := L.shift (v := d * x) (e := m + -1 * 2) (r := P.pow (d * x) m * ((d
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)
  have hn2 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨hp1.1, Hr, hn3⟩, hp1.1, Hr, hn5⟩,
      ⟨⟨Hr, (L.root_ne_zero Hr H1)⟩,
      Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hn8 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination d * h)
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots_holds_real :
  rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots_holds_complex :
  rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>

      rubi01_02_02_02Rule032XPowerOverQuarticTrinomialExpansionAnyCoefficientsAtWrittenRoots_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
