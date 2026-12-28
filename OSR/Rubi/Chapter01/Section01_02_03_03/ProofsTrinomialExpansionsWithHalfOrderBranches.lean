module

public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules023To025OfBinomialAndTrinomialByExpansion
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Toolkit.LocallyConstantFactor
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Half-order trinomial poles with the written branch and scale conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [RCLike 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem half_pole_powers (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P)
    {x n : 𝕜} (hx : P.powDefined x n)
    (hn : (∃ k : ℤ, n * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, n = k) :
    P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2 ∧
      P.pow x (2 * n) = P.pow x (n * 2⁻¹) ^ 4 := by
  have hh : P.powDefined x (n * 2⁻¹) := hn.elim
    (fun ⟨k, hk⟩ => hk ▸ L.pow.int_defined x k (L.pow.ne_zero _ _ hx)) (A _ hx)
  have h₂ := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 hh rfl
    (by push_cast; ring) (by simp)
  have h₄ := L.shift (v := x) (e := 2 * n) (r := P.pow x (n * 2⁻¹) ^ 4) 4 0 hh rfl
    (by push_cast; ring) (by simp)
  exact ⟨hh, h₂.2, h₄.2⟩

/-- Use the written half-order power on its domain and retain the polynomial balance. -/
def rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch : CalculusRule :=
  { rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
      .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n")),
      .ne (.var "e") (.int 0),
      .ne (.var "c") (.int 0),
      .defined (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2))] }

/-- The heads `rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.heads : List OSR.HeadSemantics := []

private theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.conditions
      rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.body rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.result rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hh x hF => ?_
  simp only [rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch, rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate] at hh hF ⊢
  read_rule at hh hF ⊢
  simp only [IsDifferentiableTerm, assignmentWithIntegrals, String.reduceEq, ite_false, ite_true] at ⊢
  read_rule
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hb, hn, he, hc, hr⟩ := hh
  obtain ⟨hx, -, hN⟩ := hF
  obtain ⟨hy, p1, p2⟩ := half_pole_powers L A hx hn
  rw [p1, p2] at hN ⊢
  obtain ⟨⟨-, -⟩, hd⟩ := hr
  have pinv (u : 𝕜) : P.pow u (-1) = u⁻¹ := by simpa using L.pow.pow_int u (-1)
  rw [pinv, pinv] at hd
  have r2 := L.root_sq _ hd
  generalize I.root (2 * d * e⁻¹ + -1 * b * c⁻¹) 2 = r at *
  generalize P.pow x (n * 2⁻¹) = y at *
  have ea : a = c * (d * e⁻¹) ^ 2 := by
    field_simp
    linear_combination -hb
  have eb : b = c * (2 * (d * e⁻¹) - r ^ 2) := by
    rw [r2]
    field_simp
    ring
  have eq : a + b * y ^ 2 + c * y ^ 4 =
      c * ((d * e⁻¹ + r * y + y ^ 2) * (d * e⁻¹ + -1 * r * y + y ^ 2)) := by
    rw [ea, eb]
    ring
  rw [eq] at hN
  have hu := left_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have hw := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have cr : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  refine ⟨by tauto, by tauto, ?_⟩
  rw [eq]
  have ed : d = e * (d * e⁻¹) := by field_simp
  rw [show d + e * y ^ 2 = e * (d * e⁻¹ + y ^ 2) by rw [mul_add, ← ed]]
  generalize d * e⁻¹ = D at *
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hu hw ⊢
  field_simp
  ring

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_real : rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.heads], fun E _ =>
    rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_of_laws (InterpretationLaws.realWithHeads E) NonintegerPowerImpliesAllPowers.real⟩

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_complex : rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned_of_integers [(.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
    (fun E env hc hi e he => by
      have hj := exists_integer_of_int ((hc _ (.tail _ (.tail _ (.head _)))).resolve_right
        (fun h => h.2 ((hi (.var "n") (mem_of_isOneOf (by decide))).imp
          fun _ hk => (intValue?_eq_some_iff _ _).2 hk)))
      obtain rfl := List.mem_singleton.1 he
      exact hj)
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch.heads])
    (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 =>
    rubi01_02_03_03Rule023BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)
      (fun _ h hn => h.elim .inl fun h => (hn h.2).elim)

/-- Use the written half-order power on its domain and retain the polynomial balance. -/
def rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch : CalculusRule :=
  { rubi01_02_03_03Rule025BinomialOverTrinomialExpansion with
    id := "integration.rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:67"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
      .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n")),
      .ne (.var "e") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.int 0)] }

/-- No extra heads are used. -/
noncomputable def rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.heads : List OSR.HeadSemantics := []

private theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_of_laws (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.conditions
      rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.body rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.result rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hh x hF => ?_
  simp only [rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch, rubi01_02_03_03Rule025BinomialOverTrinomialExpansion] at hh hF ⊢
  read_rule at hh hF ⊢
  simp only [IsDifferentiableTerm, assignmentWithIntegrals, String.reduceEq, ite_false, ite_true] at ⊢
  read_rule
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hb, hn, he, hc, hr⟩ := hh
  obtain ⟨hx, -, hN⟩ := hF
  obtain ⟨hy, p1, p2⟩ := half_pole_powers L A hx hn
  rw [p1, p2] at hN ⊢
  obtain ⟨⟨⟨-, -⟩, hd⟩, hr⟩ := hr
  have r2 := L.root_sq _ hd
  generalize I.root (-2 * d * e⁻¹ + -1 * b * c⁻¹) 2 = r at *
  generalize P.pow x (n * 2⁻¹) = y at *
  have ea : a = c * (d * e⁻¹) ^ 2 := by
    field_simp
    linear_combination -hb
  have eb : b = c * (-2 * (d * e⁻¹) - r ^ 2) := by
    rw [r2]
    field_simp
    ring
  have eq : a + b * y ^ 2 + c * y ^ 4 =
      c * ((d * e⁻¹ + r * y + -1 * y ^ 2) * (d * e⁻¹ + -1 * r * y + -1 * y ^ 2)) := by
    rw [ea, eb]
    ring
  rw [eq] at hN
  have hu := left_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have hw := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have cr : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) hr
  refine ⟨by tauto, by tauto, ?_⟩
  rw [eq]
  have ed : d = e * (d * e⁻¹) := by field_simp
  rw [show d + e * y ^ 2 = e * (d * e⁻¹ + y ^ 2) by rw [mul_add, ← ed]]
  generalize d * e⁻¹ = D at *
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hu hw ⊢
  field_simp
  ring

theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_real : rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.heads], fun E _ =>
    rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_of_laws (InterpretationLaws.realWithHeads E) NonintegerPowerImpliesAllPowers.real⟩

theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_complex : rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned_of_integers [(.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
    (fun E env hc hi e he => by
      have hj := exists_integer_of_int ((hc _ (.tail _ (.tail _ (.head _)))).resolve_right
        (fun h => h.2 ((hi (.var "n") (mem_of_isOneOf (by decide))).imp
          fun _ hk => (intValue?_eq_some_iff _ _).2 hk)))
      obtain rfl := List.mem_singleton.1 he
      exact hj)
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch.heads])
    (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 =>
    rubi01_02_03_03Rule025BinomialOverTrinomialExpansionWithHalfOrderBranch_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)
      (fun _ h hn => h.elim .inl fun h => (hn h.2).elim)

end OSR.Rubi
