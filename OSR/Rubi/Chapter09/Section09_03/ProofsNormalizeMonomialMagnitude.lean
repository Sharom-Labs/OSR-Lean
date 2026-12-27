module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules003To046
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Normalize a sum of powers by the magnitude of its first monomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

abbrev firstPowerSumMonomial : Expr := .pow (v "x") (v "r")
abbrev normalizedMonomialSum : Expr := base "a" "b" (.pow (v "x") (add (v "s") (mul (.int (-1)) (v "r"))))

/-- Take `|x^r|^m` out of the power of the sum, keeping the phase of `x^r` inside the normalized base. -/
def rubi09_03Rule046NormalizeMonomialMagnitude : CalculusRule :=
  { rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi09_03Rule046NormalizeMonomialMagnitude"
    legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42"
    result := v "I1"
    integrals := [("I1", mul (mul (.fn "u" (.args [v "x"])) (.pow (magnitude firstPowerSumMonomial) (v "m")))
      (.pow (mul (phase firstPowerSumMonomial) normalizedMonomialSum) (v "m")))]
    offCutComplex := []
    conditions := [] }

def rubi09_03Rule046NormalizeMonomialMagnitude.heads : List HeadSemantics := []

private theorem normalize_monomial_magnitude_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (Z : PositiveFactor I P)
    (absDefined : ∀ u, I.fnDefined .abs u)
    (absPos : ∀ u, u ≠ 0 → I.lt 0 (I.fn .abs u)) :
    ReductionHoldsForAllExponents I P "x" [] rubi09_03Rule046NormalizeMonomialMagnitude.body
      rubi09_03Rule046NormalizeMonomialMagnitude.result rubi09_03Rule046NormalizeMonomialMagnitude.integrals := by
  refine L.one_integral_reduction_holds fun env _ x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi09_03Rule046NormalizeMonomialMagnitude, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting,
    firstPowerSumMonomial, normalizedMonomialSum, base, phase, magnitude, add, mul, inv, v] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨hu, ⟨hr, hs⟩, hv⟩ := hF
  obtain ⟨hd, es⟩ := L.pow_eq_pow_mul_pow_sub hr hs
  let X := P.pow x (env "r")
  let M := I.fn .abs X
  let Y := env "a" + env "b" * P.pow x (env "s" + -1 * env "r")
  have hpos := absPos X (L.alg.ne_zero _ _ hr)
  have hm : P.powDefined M (env "m") := Z.defined _ _ hpos
  have h0 := L.pow.ne_zero _ _ hm
  have split : M * ((X * M⁻¹) * Y) = env "a" * X + env "b" * P.pow x (env "s") := by
    rw [es]
    change M * ((X * M⁻¹) * Y) = env "a" * X + env "b" * (X * P.pow x (env "s" + -1 * env "r"))
    dsimp only [Y]
    field_simp
  have hv' : P.powDefined (M * ((X * M⁻¹) * Y)) (env "m") := by rwa [split]
  obtain ⟨hp, he⟩ := Z.pow_mul_of_int_or_pos L.pow L.alg (.inr hpos) hv'
  rw [split] at he
  exact ⟨fun _ => 0, fun _ => 1, 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨hu, ⟨⟨hr, absDefined _⟩, hm⟩⟩, ⟨⟨⟨hr, ⟨⟨hr, absDefined _⟩, h0⟩⟩, .inr hd⟩, hp⟩⟩,
    by rw [zero_add, one_mul, mul_assoc, ← he]⟩

theorem rubi09_03Rule046NormalizeMonomialMagnitude_holds_real :
    rubi09_03Rule046NormalizeMonomialMagnitude.HoldsForAllExponentsWithHeads
      rubi09_03Rule046NormalizeMonomialMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule046NormalizeMonomialMagnitude.heads], fun E _ => ?_⟩
  exact normalize_monomial_magnitude_holds (InterpretationLaws.realWithHeads E)
    (PositiveFactor.realWithHeads E) (fun _ => trivial) (fun _ => MagnitudePowerTransfer.real.pos)

theorem rubi09_03Rule046NormalizeMonomialMagnitude_holds_complex :
    rubi09_03Rule046NormalizeMonomialMagnitude.HoldsForAllExponentsWithHeads
      rubi09_03Rule046NormalizeMonomialMagnitude.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule046NormalizeMonomialMagnitude.heads], fun E _ => ?_⟩
  exact normalize_monomial_magnitude_holds (InterpretationLaws.complexWithHeads E)
    (PositiveFactor.complexWithHeads E) (fun _ => trivial) (fun _ => MagnitudePowerTransfer.complex.pos)

example :
    let env : String → ℝ := fun k => if k = "x" then -1 else if k = "a" then -2 else if k = "s" then 2
      else if k = "m" then 2⁻¹ else 1
    let E : HeadInterpretation ℝ := { (HeadInterpretation.none (α := ℝ)) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi09_03Rule046NormalizeMonomialMagnitude.conditions ∧
      TermIsDefined I P env rubi09_03Rule046NormalizeMonomialMagnitude.body := by
  norm_num [rubi09_03Rule046NormalizeMonomialMagnitude, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting,
    AllConditionsHold, TermIsDefined, evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.mem_slitPlane_iff,
    Real.rpow_one, Real.rpow_two, Complex.cpow_one, Complex.cpow_two]
  exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩

example :
    let env : String → ℂ := fun k => if k = "x" then -1 else if k = "a" then -2 else if k = "s" then 2
      else if k = "m" then 2⁻¹ else 1
    let E : HeadInterpretation ℂ := { (HeadInterpretation.none (α := ℂ)) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P env rubi09_03Rule046NormalizeMonomialMagnitude.conditions ∧
      TermIsDefined I P env rubi09_03Rule046NormalizeMonomialMagnitude.body := by
  norm_num [rubi09_03Rule046NormalizeMonomialMagnitude, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting,
    AllConditionsHold, TermIsDefined, evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.mem_slitPlane_iff,
    Real.rpow_one, Real.rpow_two, Complex.cpow_one, Complex.cpow_two]
  exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩

end OSR.Rubi
