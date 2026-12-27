module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules008To040
public import OSR.Toolkit.ScaledXPowersAcrossCut
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules031To040OfXPowerAndQuadraticBinomialPowerByRewriting

@[expose] public section
noncomputable section

/-! # The scaled powers of `x` in three quadratic reductions have no cut for integer order -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "xE" => Expr.var "x"
local notation "mE" => Expr.var "m"
local notation "cE" => Expr.var "c"
local notation "cxE" => Expr.app2 OSR.BinaryOperation.mul cE xE
local notation "kE" => Expr.fn "k" (Expr.args [mE])
local notation "scaledBody" D => Expr.app2 OSR.BinaryOperation.mul (Expr.pow cxE mE) D

/-- The new powers of `x` are integral, so they do not require a cut. -/
def rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- The new powers of `x` are integral, so they do not require a cut. -/
def rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting with
  id := rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- The new powers of `x` are integral, so they do not require a cut. -/
def rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingIntegralXPowers : CalculusRule := { rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting with
  id := rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.heads

theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingIntegralXPowers_holds_complex :
    rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression) (hold E hE).1 (hold E hE).2


/-- The point `x = -1` with `a = b = 1`, `c = -1`, `m = 3`, `p = 3/2`, `k(m) = 1`. -/
def ScaledIntegralXPowersExample (R : CalculusRule) : Prop :=
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun key => if key = "c" then -1 else if key = "m" then 3 else if key = "p" then 3/2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      (∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) R.body)

private theorem scaled_integral_x_powers_example {R : CalculusRule} {q : Expr}
    (hc : R.conditions = scaledXIntegralConditions)
    (hb : R.body = scaledBody (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow xE (.int 2)))) q))
    (hq : q = .var "p" ∨ q = .int (-1)) : ScaledIntegralXPowersExample R := by
  unfold ScaledIntegralXPowersExample
  rw [hc, hb]
  dsimp only
  constructor
  · simp [scaledXIntegralConditions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    exact ⟨⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨3, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩⟩
  · have h : ContinuousAt (fun z : ℂ => 1+z^2) (-1) := by fun_prop
    have hs : ∀ᶠ z in 𝓝 (-1 : ℂ), 1+z^2 ∈ Complex.slitPlane :=
      h.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hne : ∀ᶠ v : ℂ in 𝓝 (-1), v ≠ 0 := continuousAt_id.eventually_ne (by norm_num)
    filter_upwards [hs,hne] with v hv h0
    rcases hq with rfl | rfl <;>
      simp [DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Function.update,
        zpow_ofNat, hv, h0, Complex.cpow_ofNat] <;>
      exact Or.inr ⟨3, by norm_num⟩


theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers_instance : ScaledIntegralXPowersExample rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers :=
  scaled_integral_x_powers_example rfl rfl (Or.inl rfl)

theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers_instance : ScaledIntegralXPowersExample rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingIntegralXPowers :=
  scaled_integral_x_powers_example rfl rfl (Or.inl rfl)

theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingIntegralXPowers_instance : ScaledIntegralXPowersExample rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingIntegralXPowers :=
  scaled_integral_x_powers_example rfl rfl (Or.inr rfl)

end OSR.Rubi
