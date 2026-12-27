module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
public import OSR.Toolkit.PowersAsMultipleAngleSums
public import OSR.Toolkit.TwoLinearFactors
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # A product of three trigonometric powers as sums of harmonics -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

namespace ThreeHarmonicSums

def affineCall (F a b : String) : Expr := .fn F (.args [.linearFactor a b])

def shiftedAngle (a b s : String) : Expr := .app2 .add (.linearFactor a b) (.var s)

def cosineRewrite (F a b s : String) : Condition :=
  .pred rewritesSymbol "x" (.args [affineCall F a b, .app1 .cos (shiftedAngle a b s)]) .nil

end ThreeHarmonicSums

open ThreeHarmonicSums

/-- Use one product sum for the first two factors and one harmonic sum for the third. -/
def rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles : CalculusRule :=
  { rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated with
    id := "integration.rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles"
    integrals := [("I1", .app2 .mul
      (.multipleAngleProductSum (shiftedAngle "a" "b" "s") (.var "p") (shiftedAngle "c" "d" "t") (.var "q"))
      (.multipleAngleSum (.int 0) (.int 1) (shiftedAngle "e" "f" "u") (.var "r")))]
    independent := ["a", "b", "p", "c", "d", "q", "e", "f", "r", "s", "t", "u"]
    description := "Expand all three trigonometric powers into finite sums of harmonics"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0), .int (.var "q"), .ge (.var "q") (.int 0),
      .int (.var "r"), .ge (.var "r") (.int 0), cosineRewrite "F" "a" "b" "s",
      cosineRewrite "G" "c" "d" "t", cosineRewrite "H" "e" "f" "u"] }

noncomputable def rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads : List HeadSemantics :=
  [multipleAngleProductSum, multipleAngleSum, rewrites]

private theorem three_harmonic_sums_hold {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) (hC : ReadsCosine I)
    (hR : ReadsRewrites I)
    (hS : I.ext.GivesMeaning multipleAngleProductSum.sym (multipleAngleProductSumMeaning I.cos))
    (hT : I.ext.GivesMeaning multipleAngleSum.sym (multipleAngleSumMeaning I.cos)) :
    rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hd => ?_
  let r := rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles
  change ∀ c ∈ r.conditions, _ at hc
  obtain ⟨M, hM⟩ := exists_nat_of_natural_exponent L hc (by decide : naturalExponent r.conditions "p" = true)
  obtain ⟨N, hN⟩ := exists_nat_of_natural_exponent L hc (by decide : naturalExponent r.conditions "q" = true)
  obtain ⟨O, hO⟩ := exists_nat_of_natural_exponent L hc (by decide : naturalExponent r.conditions "r" = true)
  have hm := hc _ (mem_of_any (by decide : (r.conditions.any fun c => decide (c = cosineRewrite "F" "a" "b" "s")) = true))
  have hn := hc _ (mem_of_any (by decide : (r.conditions.any fun c => decide (c = cosineRewrite "G" "c" "d" "t")) = true))
  have ho := hc _ (mem_of_any (by decide : (r.conditions.any fun c => decide (c = cosineRewrite "H" "e" "f" "u")) = true))
  have h₁ := hR _ _ hm.2.2 t (hd.mono fun _ hv => hv.1.1.1)
  have h₂ := hR _ _ hn.2.2 t (hd.mono fun _ hv => hv.1.2.1)
  have h₃ := hR _ _ ho.2.2 t (hd.mono fun _ hv => hv.2.1)
  filter_upwards [h₁, h₂, h₃] with v hv₁ hv₂ hv₃
  let ρ := Function.update env "x" v
  have hp' : ρ "p" = M := (Function.update_of_ne (by decide) _ _).trans hM
  have hq' : ρ "q" = N := (Function.update_of_ne (by decide) _ _).trans hN
  have hr' : ρ "r" = O := (Function.update_of_ne (by decide) _ _).trans hO
  obtain ⟨d₁, e₁⟩ := multiple_angle_product_sum_read (P := P) (ρ := ρ) hC hS
    (y := shiftedAngle "a" "b" "s") (z := shiftedAngle "c" "d" "t")
    (m := .var "p") (n := .var "q") trivial hp' trivial hq' hv₁.1 hv₂.1
  obtain ⟨d₂, e₂⟩ := multiple_angle_sum_read (P := P) (ρ := ρ) hC hT
    (a := .int 0) (b := .int 1) (z := shiftedAngle "e" "f" "u") (p := .var "r") trivial hr' trivial trivial hv₃.1
  have hf : evalWithPowers I P ρ (affineCall "F" "a" "b") = I.cos (evalWithPowers I P ρ (shiftedAngle "a" "b" "s")) := hv₁.2
  have hg : evalWithPowers I P ρ (affineCall "G" "c" "d") = I.cos (evalWithPowers I P ρ (shiftedAngle "c" "d" "t")) := hv₂.2
  have hh : evalWithPowers I P ρ (affineCall "H" "e" "f") = I.cos (evalWithPowers I P ρ (shiftedAngle "e" "f" "u")) := hv₃.2
  refine ⟨⟨d₁, d₂⟩, ?_⟩
  change evalWithPowers I P ρ (.multipleAngleProductSum (shiftedAngle "a" "b" "s") (.var "p")
    (shiftedAngle "c" "d" "t") (.var "q")) * evalWithPowers I P ρ
      (.multipleAngleSum (.int 0) (.int 1) (shiftedAngle "e" "f" "u") (.var "r")) = _
  rw [e₁, e₂, show evalWithPowers I P ρ (.int 0) = 0 from Int.cast_zero,
    show evalWithPowers I P ρ (.int 1) = 1 from Int.cast_one, zero_add, one_mul, ← hf, ← hg, ← hh,
    ← pow_var_nat L.pow hp', ← pow_var_nat L.pow hq', ← pow_var_nat L.pow hr']
  rfl

theorem rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles_holds_real :
    rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.HoldsForAllExponentsWithHeads
      rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads .real := by
  refine ⟨by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads,
    AllHeadsHaveMeaning, multipleAngleSum, multipleAngleProductSum, rewrites, rewritesSymbol], fun E hE => ?_⟩
  exact three_harmonic_sums_hold (PolynomialLawsNearPoint.realWithHeads E) (reads_cosine_real E)
    (reads_rewrites_real (by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads]) hE)
    (hE multipleAngleProductSum (by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads]) _ rfl)
    (hE multipleAngleSum (by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads]) _ rfl)

theorem rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles_holds_complex :
    rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.HoldsForAllExponentsWithHeads
      rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads,
    AllHeadsHaveMeaning, multipleAngleSum, multipleAngleProductSum, rewrites, rewritesSymbol], fun E hE => ?_⟩
  exact three_harmonic_sums_hold (PolynomialLawsNearPoint.complexWithHeads E) (reads_cosine_complex E)
    (reads_rewrites_complex (by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads]) hE)
    (hE multipleAngleProductSum (by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads]) _ rfl)
    (hE multipleAngleSum (by simp [rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedWithMultipleAngles.heads]) _ rfl)

end OSR.Rubi
