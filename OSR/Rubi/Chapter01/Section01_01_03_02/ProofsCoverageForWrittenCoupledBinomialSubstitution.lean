module

public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSubstitutionsForEveryExponent
public import OSR.Toolkit.VariantCoverage
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsPowerSubstitution
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "ordinary" => rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution
local notation "positive" => rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable
local notation "twiceOrder" => Expr.app2 BinaryOperation.mul (Expr.int 2) (Expr.var "n")
local notation "shiftedOrder" => Expr.app2 BinaryOperation.add (Expr.var "m") (Expr.int 1)

/-- The printed coefficient cancellation and double-order selector for #84. -/
def rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten : CalculusRule :=
  { rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
      .int (.app2 .mul twiceOrder (.pow shiftedOrder (.int (-1)))), .nint twiceOrder] }

local notation "written" => rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten

local macro "readOrders" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
    Function.update, rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten,
    rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution] $loc)

/-- The literal double-order test makes the substitution valid on the whole real source. -/
theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten_holds_real :
    rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten.HoldsForAllExponents .real := by
  refine rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws
    InterpretationLaws.real fun env hc => ?_
  simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten] at hc
  read_rule at hc
  obtain ⟨-, ⟨hM, -⟩, hn⟩ := hc
  refine ⟨hM, fun v _ hv => ?_⟩
  have hpos : 0 < v := hv.resolve_right fun h => by
    obtain ⟨k, hk⟩ := h.2
    exact hn ⟨k + k, by rw [hk, Int.cast_add, ← two_mul]⟩
  refine ⟨Or.inl (Real.rpow_pos_of_pos hpos _), ?_⟩
  change (v ^ (env "m" + 1)) ^ (env "n" * (env "m" + 1)⁻¹) = v ^ env "n"
  rw [← Real.rpow_mul hpos.le]
  congr 1
  field_simp

/-- Nonintegrality of the double order implies nonintegrality of the order itself. -/
theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants written [] [ordinary, positive] .real := by
  let env : String → ℝ := fun s => if s = "m" then -1 / 2 else if s = "n" then 1 / 4
    else if s = "a1" ∨ s = "a2" then 1 else 0
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readOrders [env, Real.rpow_neg_one] at ⊢
    exact OSR.Toolkit.one_half_ne_int
  · have hp : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (isOpen_lt continuous_const continuous_id).mem_nhds zero_lt_one
    filter_upwards [hp] with v hv
    readOrders [env, hv] at ⊢
  · intro E _ env t h
    refine ⟨ordinary, by simp, ?_, h.2⟩
    have hd := h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hn := h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    readOrders [Real.rpow_neg_one] at hd hn
    readOrders [Real.rpow_neg_one] at ⊢
    refine ⟨fun hm => ?_, Or.inl (Or.inl fun k hk => hn (k + k) ?_)⟩
    · simpa [hm] using hd.1
    · push_cast
      rw [hk, two_mul]

end OSR.Rubi
