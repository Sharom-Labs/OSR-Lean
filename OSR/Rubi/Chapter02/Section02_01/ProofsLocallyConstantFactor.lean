module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRules002To015
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReductionExponent

@[expose] public section

/-!
# Rubi section 2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_01Rule008LinearPowerTimesExpPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (B : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule008LinearPowerTimesExpPowerRewriting.conditions rubi02_01Rule008LinearPowerTimesExpPowerRewriting.body rubi02_01Rule008LinearPowerTimesExpPowerRewriting.result rubi02_01Rule008LinearPowerTimesExpPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi02_01Rule008LinearPowerTimesExpPowerRewriting] at hc hF ⊢
  have hB : I.lnDefined (env "F") ∧ ∀ p, P.powDefined (env "F") p :=
    B.defined (env "F") (env "g" * env "e") (env "g" * env "f") 0 x (hN.mono fun v hv => by
      slope_values [rubi02_01Rule008LinearPowerTimesExpPowerRewriting] at hv
      convert hv.2.1 using 1; ring) (.inl (by grind))
  generalize env "F" = F, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, h3⟩ := hF
  have e1 := L.alg.ne_zero _ _ h2
  have e2 := L.alg.ne_zero _ _ (hB.2 (g * n * (e + f * x)))
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi02_01Rule008LinearPowerTimesExpPowerRewriting_holds_real : rubi02_01Rule008LinearPowerTimesExpPowerRewriting.HoldsForAllExponents .real :=
  rubi02_01Rule008LinearPowerTimesExpPowerRewriting_holds_of_laws (InterpretationLaws.real) (ExponentialBaseLaws.real .none)

theorem rubi02_01Rule008LinearPowerTimesExpPowerRewriting_holds_complex : rubi02_01Rule008LinearPowerTimesExpPowerRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_01Rule008LinearPowerTimesExpPowerRewriting_holds_of_laws (InterpretationLaws.complex) (ExponentialBaseLaws.complex .none)

end OSR.Rubi
