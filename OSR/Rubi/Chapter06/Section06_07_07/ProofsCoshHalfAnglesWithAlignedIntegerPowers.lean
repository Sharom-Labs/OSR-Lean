module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the algebraic alignment and integer power used in the split, not the selection tests. -/
def rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers : CalculusRule := { rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting with
  id := "integration.rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers"
  conditions := [.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0),
    .int (.var "m"),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0)] }

private theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.conditions
      rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.body rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.result
      rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, -, hb3⟩, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, he2⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hn : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination he2
  subst hn
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  have hS (x : 𝕜) : I.fn .sinh (d + e * x) =
      2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) :=
    (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).2
  simp only [hs, hS] at hb2 hb3 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)
    ((-k : ℤ) : 𝕜)) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  have hT (x : 𝕜) (h : P.powDefined (2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) k) : I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    intro h1
    simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have hS0 := hT t hb3.self_of_nhds
  refine ⟨⟨hb1, hb2.mono fun x h => fc.tanh_of _ (hC x h).2, (hb2.and hb3).mono fun x h =>
    K.int_defined _ _ ?_⟩, fun Φ h1 => ⟨K.int_defined _ _ hg, ?_⟩⟩
  · rw [fc.tanh_eq]
    exact mul_ne_zero (hT x h.2) (inv_ne_zero (hC x h.1).2)
  refine (h1.const_mul _).congr_deriv ?_
  simp only [K.pow_int, fc.tanh_eq, mul_zpow, zpow_neg, inv_zpow]
  rw [← zpow_natCast, zpow_comm]
  field_simp
  simp only [zpow_natCast]
  field_simp

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_real : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.HoldsForAllExponents .real :=
  rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_off_all_cuts : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.HoldsOffAllCuts .complex :=
  rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_complex :
    rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.HoldsForAllExponents .complex := by
  intro env hc t hF
  let I := FieldInterpretation.complex
  have L := InterpretationLaws.complex
  have he := hc _ (List.mem_cons_self ..)
  have hm := hc _ (by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers] : (.int (.var "m")) ∈ rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.conditions)
  have hn := hc _ (by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers] : (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) ∈ rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.conditions)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · change i ∈ rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals at hi
    obtain rfl : i = rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals.head! := by simpa [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting] using hi
    filter_upwards [hF] with v hv
    simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, HasValueOffCuts,
      Expr.variesWith, Expr.varList, evalWithPowers, PrincipalDomain.complex, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hv ⊢
    obtain ⟨⟨hf, hs⟩, hb⟩ := hv
    have hm' : ∃ j : ℤ, env "m" = j := by
      obtain ⟨j, hj⟩ := hm.2
      exact ⟨j, (I.toInt?_eq _ _).1 hj⟩
    obtain ⟨j, hj⟩ := hm'
    let u := env "d" * (2 : ℂ)⁻¹ + env "e" * v * (2 : ℂ)⁻¹
    have hu : env "d" + env "e" * v = 2 * u := by dsimp [u]; ring
    have hs' := L.pow.ne_zero _ _ hs
    change I.fn .sinh (env "d" + env "e" * v) ≠ 0 at hs'
    rw [(L.fn.cosh_two_mul_and_sinh_two_mul _ _ hu).2] at hs'
    have hS : I.fn .sinh u ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs')
    have hC : I.fn .cosh u ≠ 0 := right_ne_zero_of_mul hs'
    refine ⟨hf, L.fn.tanh_of _ hC, ?_⟩
    rw [show env "m" = (j : ℂ) from hj]
    simpa only [L.fn.tanh_eq] using L.pow.int_defined (I.fn .sinh u * (I.fn .cosh u)⁻¹) j
      (mul_ne_zero hS (inv_ne_zero hC))
  · have h := hΦ rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals.head! (by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting])
    simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, HasValueOffCuts, Expr.variesWith, Expr.varList,
      evalWithPowers, assignmentWithIntegralValues, PrincipalDomain.complex, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hF h ⊢
    simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex] at he hn
    obtain ⟨j, hj⟩ := hm.2
    have hj := (I.toInt?_eq _ _).1 hj
    change env "m" = (j : ℂ) at hj
    have hn' : env "n" = ((-j : ℤ) : ℂ) := by push_cast; linear_combination hn - hj
    let u := env "d" * (2 : ℂ)⁻¹ + env "e" * t * (2 : ℂ)⁻¹
    have hu : env "d" + env "e" * t = 2 * u := by dsimp [u]; ring
    obtain ⟨hc2, hs2⟩ := L.fn.cosh_two_mul_and_sinh_two_mul _ _ hu
    have hb := L.pow.ne_zero _ _ hF.2.self_of_nhds
    have hb' : env "f" + env "g" * I.fn .cosh (env "d" + env "e" * t) =
        2 * env "g" * I.fn .cosh u ^ 2 := by
      rw [hc2]
      have hsquare := L.fn.hsq u
      change I.fn .cosh u ^ 2 = 1 + I.fn .sinh u ^ 2 at hsquare
      change env "f" + env "g" * (1 + 2 * I.fn .sinh u ^ 2) = _
      linear_combination he - 2 * env "g" * hsquare
    rw [hb'] at hb ⊢
    have hg := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
    have hz := pow_ne_zero_iff (n := 2) (by decide) |>.1 (right_ne_zero_of_mul hb)
    refine ⟨hg, (h.const_mul _).congr_deriv ?_⟩
    rw [hj, hn', hs2, L.fn.tanh_eq]
    simp only [L.pow.pow_int, zpow_neg]
    rw [← inv_zpow, ← inv_zpow]
    have hratio : 2 * I.fn .sinh u * I.fn .cosh u * (2 * env "g" * I.fn .cosh u ^ 2)⁻¹ = (env "g")⁻¹ * (I.fn .sinh u * (I.fn .cosh u)⁻¹) := by field_simp
    have hpow := congrArg (fun z : ℂ => z ^ j) hratio
    simp only [mul_zpow] at hpow ⊢
    dsimp [I, u] at hpow ⊢
    linear_combination -(PowerExtension.complex.pow (env "F") (env "c" * (env "a" + env "b" * t))) * hpow

/-- Keep the algebraic alignment and integer power used in the split, not the selection tests. -/
def rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers : CalculusRule := { rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting with
  id := "integration.rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers"
  conditions := [.eq (.app2 .add (.var "f") (.var "g")) (.int 0),
    .int (.var "m"),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0)] }

private theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.conditions rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.body rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.result rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hf, ⟨k, rfl⟩, hn⟩ := hc
  obtain ⟨⟨h1, -, h2⟩, -, h3⟩ := hF
  obtain rfl : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hn
  obtain rfl : f = -g := by linear_combination hf
  have hy : d + e * x = d * 2⁻¹ + e * x * 2⁻¹ + (d * 2⁻¹ + e * x * 2⁻¹) := by ring
  have hs2 := L.sinh_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  have hc2 := L.cosh_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  have h4 := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  rw [← hy] at hs2 hc2
  have hv := L.pow.ne_zero _ _ h2
  have hw := L.pow.ne_zero _ _ h3
  have hcoth := L.fn.coth_of (d * 2⁻¹ + e * x * 2⁻¹)
  rw [L.fn.coth_eq]
  generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = s at *
  generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = c' at *
  have e1 : -g + g * I.fn .cosh (d + e * x) = 2 * g * s ^ 2 := by
    rw [hc2]; linear_combination g * h4
  have e2 : I.fn .sinh (d + e * x) = 2 * s * c' := by rw [hs2]; ring
  rw [e1] at hw ⊢
  have hg : g ≠ 0 := by
    rintro rfl
    simp at hw
  rw [e2] at hv ⊢
  have hs : s ≠ 0 := fun h => hv (by rw [h]; ring)
  have hc' : c' ≠ 0 := fun h => hv (by rw [h]; ring)
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero hc' (inv_ne_zero hs)) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := ((-k : ℤ) : 𝕜)) (-k) hg rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hv rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := ((-k : ℤ) : 𝕜)) (-k) hw rfl rfl
  rw [p1.2, p2.2, p3.2, p4.2]
  refine ⟨⟨h1, hcoth hs, p1.1⟩, p2.1, ?_⟩
  have e3 : (2 * s * c') ^ k * (2 * g * s ^ 2) ^ (-k) = g ^ (-k) * (c' * s⁻¹) ^ k := by
    rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, ← mul_zpow, ← mul_zpow]
    congr 1
    field_simp
  linear_combination -P.pow F (c * (a + b * x)) * e3

theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_real : rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.HoldsForAllExponents .real := rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_off_all_cuts : rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.HoldsOffAllCuts .complex := rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_of_laws InverseFunctionLawsNearPoint.complex


theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers_holds_complex :
    rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.HoldsForAllExponents .complex := by
  intro env hc t hF
  let I := FieldInterpretation.complex
  have L := InterpretationLaws.complex
  have he := hc _ (List.mem_cons_self ..)
  have hm := hc _ (by simp [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers] : (.int (.var "m")) ∈ rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.conditions)
  have hn := hc _ (by simp [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers] : (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) ∈ rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.conditions)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · change i ∈ rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals at hi
    obtain rfl : i = rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals.head! := by simpa [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting] using hi
    filter_upwards [hF] with v hv
    simp [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, HasValueOffCuts,
      Expr.variesWith, Expr.varList, evalWithPowers, PrincipalDomain.complex, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hv ⊢
    obtain ⟨⟨hf, hs⟩, hb⟩ := hv
    have hm' : ∃ j : ℤ, env "m" = j := by
      obtain ⟨j, hj⟩ := hm.2
      exact ⟨j, (I.toInt?_eq _ _).1 hj⟩
    obtain ⟨j, hj⟩ := hm'
    let u := env "d" * (2 : ℂ)⁻¹ + env "e" * v * (2 : ℂ)⁻¹
    have hu : env "d" + env "e" * v = 2 * u := by dsimp [u]; ring
    have hs' := L.pow.ne_zero _ _ hs
    change I.fn .sinh (env "d" + env "e" * v) ≠ 0 at hs'
    rw [(L.fn.cosh_two_mul_and_sinh_two_mul _ _ hu).2] at hs'
    have hS : I.fn .sinh u ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs')
    have hC : I.fn .cosh u ≠ 0 := right_ne_zero_of_mul hs'
    refine ⟨hf, L.fn.coth_of _ hS, ?_⟩
    rw [show env "m" = (j : ℂ) from hj]
    simpa only [L.fn.coth_eq] using L.pow.int_defined (I.fn .cosh u * (I.fn .sinh u)⁻¹) j
      (mul_ne_zero hC (inv_ne_zero hS))
  · have h := hΦ rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers.integrals.head! (by simp [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting])
    simp [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingWithAlignedIntegerPowers, rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, HasValueOffCuts, Expr.variesWith, Expr.varList,
      evalWithPowers, assignmentWithIntegralValues, PrincipalDomain.complex, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hF h ⊢
    simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, PrincipalDomain.complex] at he hn
    obtain ⟨j, hj⟩ := hm.2
    have hj := (I.toInt?_eq _ _).1 hj
    change env "m" = (j : ℂ) at hj
    have hn' : env "n" = ((-j : ℤ) : ℂ) := by push_cast; linear_combination hn - hj
    let u := env "d" * (2 : ℂ)⁻¹ + env "e" * t * (2 : ℂ)⁻¹
    have hu : env "d" + env "e" * t = 2 * u := by dsimp [u]; ring
    obtain ⟨hc2, hs2⟩ := L.fn.cosh_two_mul_and_sinh_two_mul _ _ hu
    have hb := L.pow.ne_zero _ _ hF.2.self_of_nhds
    have hb' : env "f" + env "g" * I.fn .cosh (env "d" + env "e" * t) =
        2 * env "g" * I.fn .sinh u ^ 2 := by
      rw [hc2]
      linear_combination he
    rw [hb'] at hb ⊢
    have hg := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
    have hz := pow_ne_zero_iff (n := 2) (by decide) |>.1 (right_ne_zero_of_mul hb)
    refine ⟨hg, (h.const_mul _).congr_deriv ?_⟩
    rw [hj, hn', hs2, L.fn.coth_eq]
    simp only [L.pow.pow_int, zpow_neg]
    rw [← inv_zpow, ← inv_zpow]
    have hratio : 2 * I.fn .sinh u * I.fn .cosh u * (2 * env "g" * I.fn .sinh u ^ 2)⁻¹ = (env "g")⁻¹ * (I.fn .cosh u * (I.fn .sinh u)⁻¹) := by field_simp
    have hpow := congrArg (fun z : ℂ => z ^ j) hratio
    simp only [mul_zpow] at hpow ⊢
    dsimp [I, u] at hpow ⊢
    linear_combination -(PowerExtension.complex.pow (env "F") (env "c" * (env "a" + env "b" * t))) * hpow

end OSR.Rubi
