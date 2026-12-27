module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRule043AndUnreleasedRule019
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the printed power ratio on the domain of the new factors. -/
def rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_02_01Rule043QuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts"
  conditions := rubi01_02_02_01Rule043QuarticTrinomialPowerRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))),
    (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))]
  description := "Quartic power splitting away from the new branch cuts" }

def rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `c = -1`, `p = 1/2`, `k(p) = 0`, at `x = 1/2`. -/
theorem rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts.heads rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_02_01Rule043QuarticTrinomialPowerRewritingAwayFromBranchCuts, rubi01_02_02_01Rule043QuarticTrinomialPowerRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  try simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  generalize I.ext.fn "k" [p] = j at hc hF ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by assumption
  have hs := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  obtain ⟨bm, bp, fac⟩ := quartic_unit_factors a0 c0 hs
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = (k : ℂ) := by assumption
  let U : ℂ → ℂ := fun x => a + b * x ^ 2 + c * x ^ 4
  let V : ℂ → ℂ := fun x => 1 + 2 * c * x ^ 2 * (b + s)⁻¹
  let W : ℂ → ℂ := fun x => 1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹
  have varies (r : ℂ) (hr : r ≠ 0) : HasNonzeroDerivativeNear t (fun x => 1 + 2 * c * x ^ 2 * r⁻¹) :=
    (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero hr))).const_add 1).congr
      (fun _ => by ring)
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), varies _ bp⟩, ⟨.of_forall (fun _ => by tauto), varies _ bm⟩⟩, fun ⟨sv, sw⟩ => ?_⟩
  have hp : P.powDefined (U t) p := by assumption
  have hv (r : ℂ) : P.powDefined (V t) r := .inl sv
  have hw (r : ℂ) : P.powDefined (W t) r := .inl sw
  have v0 : V t ≠ 0 := Complex.slitPlane_ne_zero sv
  have w0 : W t ≠ 0 := Complex.slitPlane_ne_zero sw
  have lv : HasLogarithmicDerivativeAt V ((2 * c * (2 * t) * (b+s)⁻¹) * (V t)⁻¹) t :=
    ⟨v0, (hasDerivAt_quartic_unit_factor c (b+s)⁻¹ t).congr_deriv (by field_simp)⟩
  have lw : HasLogarithmicDerivativeAt W ((2 * c * (2 * t) * (b + -1*s)⁻¹) * (W t)⁻¹) t :=
    ⟨w0, (hasDerivAt_quartic_unit_factor c (b + -1*s)⁻¹ t).congr_deriv (by field_simp)⟩
  have d1 (r : ℂ) : P.powDefined 1 r := .inl (by simp [Complex.mem_slitPlane_iff])
  have identity : ∀ᶠ x in 𝓝 t, U x = a * P.pow (V x) 1 * P.pow (W x) 1 * P.pow 1 0 := .of_forall fun x => by
    rw [L.pow.pow_one, L.pow.pow_one, pow_one_zero L, mul_one]
    dsimp [U, V, W]
    rw [fac x]
    ring
  obtain ⟨-, dU, dVW, dh, eq⟩ := L.hasDerivAt_product_pow_factor_zero (k := k) (e := p + -1 * (k : ℂ)) rfl identity hp lv lw
    (HasLogarithmicDerivativeAt.const (c := (1 : ℂ)) one_ne_zero t) hv hw d1
  simp only [one_mul, zero_mul, pow_one_zero L, mul_one] at dVW dh eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' first | assumption | exact hD | exact hv _ | exact hw _ | apply And.intro
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hD | exact hv _ | exact hw _ | exact L.pow.int_defined a k a0 | apply And.intro
  · simpa only [L.pow.pow_int] using dh
  · simpa only [L.pow.pow_int] using eq

end OSR.Rubi
