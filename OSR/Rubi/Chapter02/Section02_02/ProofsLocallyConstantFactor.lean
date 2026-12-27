module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_02.StatedRule004
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReductionExponent

@[expose] public section

/-!
# Rubi section 2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (B : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.conditions rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.body rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.result rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting] at hc hF ⊢
  have hG : I.lnDefined (env "G") ∧ ∀ p, P.powDefined (env "G") p :=
    B.defined (env "G") (env "j" * env "h") (env "j" * env "i") 0 x (hN.mono fun v hv => by
      slope_values [rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting] at hv
      convert hv.1.2.1 using 1; ring) (.inl (by grind))
  have hB : I.lnDefined (env "F") ∧ ∀ p, P.powDefined (env "F") p :=
    B.defined (env "F") (env "g" * env "e") (env "g" * env "f") 0 x (hN.mono fun v hv => by
      slope_values [rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting] at hv
      convert hv.2.1.1 using 1; ring) (.inl (by grind))
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m,
      env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hF
  have e1 := L.alg.ne_zero _ _ h2
  have e2 := L.alg.ne_zero _ _ h4
  have e3 := L.alg.ne_zero _ _ h5
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.heads rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.heads], fun E _ => rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (ExponentialBaseLaws.real E)⟩

theorem rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.heads rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F", "G"] ["g", "j"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting.heads], fun E _ => rubi02_02Rule004LinearPowerTimesExpPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E)⟩

end OSR.Rubi
