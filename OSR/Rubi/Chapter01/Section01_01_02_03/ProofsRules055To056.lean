module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SampleValues
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.3.3 #49 fails over `ℝ` at `c = -1`, `d = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_not_holds_real : ¬rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting h (by simp [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.lookup])
    (fun s => if s = "c" then -1 else if s = "d" then 4 else 1)
    (by real_defined [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #68: rewriting as the same integral. -/
theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.body rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed square-root ratio, with the new radicand off its cut. -/
def rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2))))]
  description := "Square-root normalization away from the cut of the new radicand" }

def rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `c = -1`, `d = 4`, `a = b = 1`, at `x = (1 + Complex.I) / 2`. -/
theorem rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  casesm* _ ∧ _
  have hA : c ≠ 0 := by assumption
  have hB : d ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => c + d * x ^ 2
  let U : ℂ → ℂ := fun x => 1 + d * c⁻¹ * x ^ 2
  have fac : ∀ x, U x = c⁻¹ * W x := fun x => by dsimp [U, W]; field_simp [hA] <;> ring
  have hd : HasDerivAt W (d * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c
  have slope : HasNonzeroDerivativeNear t U := by
    refine (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hB (inv_ne_zero hA))).const_add 1).congr ?_
    intro x
    dsimp [U] <;> ring
  refine ⟨⟨.of_forall (fun _ => by first | exact hA | exact ⟨hA, trivial⟩ | tauto), slope⟩, fun cut => ?_⟩
  have hW : I.rootDefined (W t) 2 := by assumption
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, u0⟩).2.2.2
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero (inv_ne_zero hA) hd hW w0 hU fac, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  generalize I.root (U t) 2 = R at uR ⊢
  generalize I.root (W t) 2 = S at wR ⊢
  field_simp

end

end OSR.Rubi
