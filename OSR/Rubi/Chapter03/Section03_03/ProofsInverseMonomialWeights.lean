module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Absorbing an inverse affine factor at any real order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_mul_defined_powers {x y q : ℝ}
    (hx : PowerExtension.real.powDefined x q) (hy : PowerExtension.real.powDefined y q) :
    PowerExtension.real.powDefined (x*y) q ∧ PowerExtension.real.pow (x*y) q =
      PowerExtension.real.pow x q * PowerExtension.real.pow y q := by
  let L := InterpretationLaws.real
  by_cases hi : ∃ k : ℤ, q = k
  · obtain ⟨k,rfl⟩ := hi
    exact ⟨L.pow.int_defined _ k (mul_ne_zero (L.pow.ne_zero _ _ hx) (L.pow.ne_zero _ _ hy)), by
      simp only [L.pow_int, mul_zpow]⟩
  · have hx' : 0 < x := hx.resolve_right fun h => hi h.2
    have hy' : 0 < y := hy.resolve_right fun h => hi h.2
    exact ⟨Or.inl (mul_pos hx' hy'), Real.mul_rpow hx'.le hy'.le⟩

def rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders : CalculusRule :=
  { rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting with
    id := "integration.rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders"
    legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:21"
    conditions := [.eq (.var "m") (.var "q")] }

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders_holds_real : rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders, rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hx, _, hy⟩, hlog⟩ := hF
  rw [hc] at hx ⊢
  have h0 := L.pow.ne_zero _ _ hx
  have he : x * (env "f" + env "g" * x⁻¹) = env "g" + env "f" * x := by
    field_simp [h0]
    ring
  obtain ⟨hd, hv⟩ := real_mul_defined_powers hx hy
  rw [he] at hd hv
  simp only [assignmentWithIntegrals, exprValue, String.reduceEq, ite_true, Function.update_self,
    Function.update_of_ne, ne_eq, not_false_eq_true]
  exact ⟨⟨hd, hlog⟩, by rw [hv]⟩

/-- Both weight exponents are `−1/2`; the logarithm has argument one. -/
def affineLogInverseWeightSample (s : String) : ℝ :=
  if s = "m" ∨ s = "q" then -(1/2) else if s = "n" then 0 else 1

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders_instance_real :
    (∀ c ∈ rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineLogInverseWeightSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update affineLogInverseWeightSample "x" x) rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      affineLogInverseWeightSample]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingWithMatchingOrders, rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      PowerExtension.real, affineLogInverseWeightSample, Real.rpow_neg_one, Real.rpow_zero, Real.one_rpow,
      hx, hx.ne', add_pos zero_lt_one hx, add_pos zero_lt_one (inv_pos.mpr hx)]

end OSR.Rubi
