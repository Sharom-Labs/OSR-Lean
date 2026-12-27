module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialQuotient
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRootForEveryExponent
import OSR.Toolkit.QuotientOfRoots
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The binomial-quotient coordinate on the positive real component -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def binomialBase : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))

/-- Use `y = x^n/(a + b x^n)` for `a > 0` where `x` and the binomial are positive.
The coordinate is unchanged, but the prefactor simplifies to `a^(p + (m + 1)/n)/n`. -/
def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase : CalculusRule :=
  { rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution with
    id := "integration.rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:97"
    result :=
      .app2 .mul
        (.app2 .mul
          (.pow (.var "a")
            (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))
          (.pow (.var "n") (.int (-1))))
        (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int (-1))))
      (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1))))]
    offCutReal := [.var "x", .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))]
    description := "Rubi 4.17.3.0 1.1.3.2 #97: binomial quotient on the positive component"
    conditions := [.gt (.var "a") (.int 0), .ne (.var "n") (.int 0)] }

/-- The quotient substitution uses no semantic heads. -/
def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase_holds_real :
    rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase.heads]) ?_ ?_
  · intro E env hc _
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase] at hc
    read_rule at hc
    obtain ⟨t, -, ht⟩ := exists_pos_of_real_binomial_pos hc.2 (b := env "b") (.inl hc.1)
    refine ⟨t, ht.mono fun z ⟨hz, hW⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution]
      read_rule
      exact ⟨.inl hz, .inl hz, .inl hW⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simpa [DefinedWithPowers, evalWithPowers] using hz
      · refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl hz
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
          read_rule; exact hW
  · intro E
    have L := InterpretationLaws.realWithHeads E
    let U (env : String → ℝ) := env "a" + env "b" * env "x" ^ env "n"
    simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionPositiveBase,
      rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution]
    refine L.substitution_holds_with_locally_constant_factor (F := rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.body) (fun ρ => 0 < ρ "x" ∧ 0 < U ρ)
      (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc t ht => ?_
    · obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have hx := (h2 (.var "x") (by simp)).2
      have hW := (h2 binomialBase (by simp [binomialBase])).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hx hW
      simp only [binomialBase] at hW
      read_rule at hx hW
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, hx, hW⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      rfl
    · simp only [U, Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
        Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x")] at ht
      simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution] at ht ⊢
      read_rule at hc ⊢
      generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at hc ht ⊢
      obtain ⟨ha, hn⟩ := hc
      change 0 < a at ha
      let S : ℝ := p + (m + 1) * n⁻¹
      let B (z : ℝ) := a + b * z ^ n
      let y (z : ℝ) := z ^ n * (B z)⁻¹
      refine ⟨a ^ S * n⁻¹, fun z => n * a * y z * z⁻¹ * (B z)⁻¹, ht.mono fun z ⟨_, hz, hB⟩ => ?_⟩
      have hy : 0 < y z := mul_pos (Real.rpow_pos_of_pos hz _) (inv_pos.2 hB)
      have hq : IsQuotientOfRootsAt (PowerExtension.realWithHeads E) a (B z) n 1 m S z (y z) := by
        simpa only [inv_one, mul_one, Real.rpow_one] using
          (isQuotientOfRootsAt_real (E := E) (κ := 1) (m := m) (s := S) one_ne_zero hn hz hB ha)
      obtain ⟨hd, h0, hval⟩ := L.quotient_of_roots_integrand (B := b) rfl one_ne_zero hn hz.ne' rfl (.inl hB) hq
      have ⟨hSlope, hSlope0⟩ := L.hasStrictDerivAt_pow_div_binomial hn ha.ne' (.inl hz) hB.ne'
      have hslope_eq : n * z ^ n * z⁻¹ * a * ((a + b * z ^ n) ^ 2)⁻¹ = n * a * y z * z⁻¹ * (B z)⁻¹ := by
        dsimp [y, B]; rw [pow_two, mul_inv]; ring
      simp only [realWithHeads_pow] at hSlope hSlope0
      rw [hslope_eq] at hSlope hSlope0
      change 0 < B z at hB
      have hc' : 0 < 1 + -1 * b * y z := by
        rw [one_sub_mul_quotient hB.ne' (show B z = a + b * z ^ n from rfl)]
        exact mul_pos ha (inv_pos.2 hB)
      simp only [realWithHeads_pow, Real.rpow_one, one_mul, inv_one, mul_one] at hd h0 hval
      simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, realWithHeads_pow]
      refine ⟨⟨⟨.inl hz, .inl hz, hB.ne'⟩, hSlope, hSlope0⟩,
        ⟨⟨⟨hn, .inl ha⟩, hn⟩, rfl⟩, ⟨⟨hn, .inl hy⟩, ⟨hn, .inl hc'⟩, h0⟩, ?_⟩
      exact hval

end OSR.Rubi
