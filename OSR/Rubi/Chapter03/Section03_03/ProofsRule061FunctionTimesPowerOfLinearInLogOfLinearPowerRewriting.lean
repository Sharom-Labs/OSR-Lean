module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRule061
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.LogarithmFactor

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: a locally constant factor in a logarithm

RUBI substitutes one term for another in the result; they differ by a factor that does not change
with `x` near a point off the branch cuts (`OSR.Toolkit.power_factor_eventually_const`).  The integral that remains has
this factor written out. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Where the integrand has a value, so do its two powers. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_powers_defined_of_integrand_defined (I : FieldInterpretation 𝕜) (P : PowerExtension I) (ρ : String → 𝕜) (h : DefinedWithPowers I P ρ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.body) :
    P.powDefined (ρ "e" + ρ "f" * ρ "x") (ρ "m") ∧ P.powDefined (ρ "d" * P.pow (ρ "e" + ρ "f" * ρ "x") (ρ "m")) (ρ "n") := by
  simp only [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] at h
  tauto

/-- The new integrand has the value of the old one, wherever `d^n` and `(e + f x)^(m n)` have one. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_integrand_of_residual_integral_eq_integrand (L : InterpretationLaws I P) (ρ : String → 𝕜) (h : DefinedWithPowers I P ρ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.body)
    (d1 : P.powDefined (ρ "d") (ρ "n")) (d2 : P.powDefined (ρ "e" + ρ "f" * ρ "x") (ρ "m" * ρ "n")) :
    DefinedWithPowers I P ρ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals.head!.2 ∧
      evalWithPowers I P ρ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals.head!.2 = evalWithPowers I P ρ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.body := by
  simp only [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting, List.head!, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, L.pow.pow_neg_one, Int.cast_neg,
    Int.cast_one, Int.reduceNeg, true_and, and_true, ne_eq, Expr.closed, Bool.false_eq_true, false_and,
    false_or] at h ⊢
  obtain ⟨-, e1⟩ := L.pow_mul_pow_neg d1
  obtain ⟨-, e2⟩ := L.pow_mul_pow_neg d2
  generalize (ρ "e" + ρ "f" * ρ "x") = z at *
  have n1 : P.pow (ρ "d") (ρ "n") ≠ 0 := fun h0 => by simp [h0] at e1
  have n2 : P.pow z (ρ "m" * ρ "n") ≠ 0 := fun h0 => by simp [h0] at e2
  have k : ρ "c" * (P.pow (ρ "d" * P.pow z (ρ "m")) (ρ "n") *
      (P.pow (ρ "d") (ρ "n") * P.pow z (ρ "m" * ρ "n"))⁻¹) * P.pow (ρ "d") (ρ "n") *
      P.pow z (ρ "m" * ρ "n") = ρ "c" * P.pow (ρ "d" * P.pow z (ρ "m")) (ρ "n") := by
    field_simp
  have n3 : P.powDefined (P.pow (ρ "d") (ρ "n") * P.pow z (ρ "m" * ρ "n")) (-1) := by
    simpa using L.pow.int_defined _ (-1) (mul_ne_zero n1 n2)
  rw [k]
  tauto

/-- Over ℂ the points where `e + f x` is a negative real number are left out. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.heads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.heads], fun E _ => ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_,
    reductionHoldsForAllExponents_of_equal_integrands (by decide) fun env hc v hF => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    have h1 := hc _ List.mem_cons_self
    simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at h1
    exact ⟨.of_forall fun v => by simp [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting, DefinedWithPowers], (((HasNonzeroDerivativeNear.var t).const_mul h1).const_add
      (env "e")).congr fun v => by simp [evalWithPowers, show rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.x = "x" from rfl]⟩
  · have h1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] at h1
    obtain ⟨hF, hs⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF
    have h2 := (hs _ List.mem_cons_self).2
    have h3 := rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_integrand_of_residual_integral_eq_integrand (.complexWithHeads E) (Function.update env "x" v) hF (by simpa using h1) (.inl h2)
    exact ⟨h3.1, h3.2.trans (evalWithPowers_undefinedOnBranchCutsOf _ _).symm⟩

/-- `rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting` over ℝ: `(e + f x)^(m n)` has a value wherever the integrand has one, if `m n` is an
integer or `m` is not even. -/
def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOverReals : CalculusRule := {rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting with
  id := rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.id ++ "OverReals"
  conditions := [.defined (.pow (.var "d") (.var "n")), .or (.int (.app2 .mul (.var "m") (.var "n")))
    (.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))]
  offCutComplex := [] }

/-- The heads `rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOverReals` uses, with their registered meanings. -/
def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOverReals.heads : List HeadSemantics := []

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOverReals_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOverReals.heads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOverReals .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOverReals.heads], fun E _ => reductionHoldsForAllExponents_of_equal_integrands (by decide)
    fun env hc v hF => ?_⟩
  change DefinedWithPowers _ _ (Function.update env "x" v) rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.body at hF
  have h1 := hc _ List.mem_cons_self
  have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or,
    true_and] at h1 h2
  refine rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_integrand_of_residual_integral_eq_integrand (.realWithHeads E) (Function.update env "x" v) hF (by simpa using h1) ?_
  obtain ⟨h3, h4⟩ := rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_powers_defined_of_integrand_defined _ _ _ hF
  simp only [String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    PowerExtension.realWithHeads] at h1 h3 h4 ⊢
  generalize env "e" + env "f" * v = z at *
  rcases h3 with hz | ⟨hz, k, hk⟩
  · exact .inl hz
  by_cases hn : ∃ j : ℤ, env "n" = j
  · obtain ⟨j, hj⟩ := hn
    exact .inr ⟨hz, k * j, by rw [hk, hj, Int.cast_mul]⟩
  rcases h2 with ⟨j, hj⟩ | ⟨-, h2⟩
  · exact .inr ⟨hz, j, ((intValue?_eq_some_iff _ _).1 hj)⟩
  refine .inl (lt_of_not_ge fun hz' => ?_)
  have hodd : Odd k := by
    refine Int.not_even_iff_odd.1 fun ⟨j, hj⟩ => h2 ⟨j, (intValue?_eq_some_iff _ _).2 ?_⟩
    rw [(PowerDerivativeLaws.realWithHeads E).pow_int, hk, hj]
    push_cast
    rw [zpow_neg_one]
    ring
  have h5 := (h1.resolve_right fun h => hn h.2)
  have h6 := h4.resolve_right fun h => hn h.2
  rw [hk, Real.rpow_intCast] at h6
  exact (hodd.zpow_neg (lt_of_le_of_ne hz' hz)).not_gt (pos_of_mul_pos_right h6 h5.le)

end

end OSR.Rubi
