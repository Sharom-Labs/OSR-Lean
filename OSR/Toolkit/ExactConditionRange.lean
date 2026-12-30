module

public import OSR.Toolkit.VariantCoverage

@[expose] public section

namespace OSR.Calculus

open OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written result, substitutions, and residual integrands have values at
this point for some values of the residual integrals. The source parameters
cannot be changed to make the result defined. -/
def CoverageReading.WrittenResultAt (S : CoverageReading 𝕜) (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (r : CalculusRule) (env : String → 𝕜) (t : 𝕜) : Prop :=
  ∃ w : String → 𝕜,
    (∀ s, s ∉ r.residualIntegralHoles → w s = Function.update env r.x t s) ∧
      S.defined r w r.result ∧ ∀ i ∈ r.integrals,
        match r.shape with
        | .antiderivShared => S.defined r w i.2
        | .antiderivSubst =>
          match r.substs.lookup i.1 with
          | none => S.defined r (Function.update env r.x t) i.2
          | some g => S.defined r (Function.update env r.x t) g ∧
              S.defined r (Function.update env r.x (evalWithPowers I P (Function.update env r.x t) g)) i.2
        | _ => S.defined r (Function.update env r.x t) i.2

/-- Necessity: at every local source point outside the stated conditions, the
written result or one of its residuals has no value. This certificate is paired
with the rule's all-exponent antiderivative proof for sufficiency. -/
def CoverageReading.ConditionsNecessary (S : CoverageReading 𝕜) (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (r : CalculusRule) : Prop :=
  ∀ env t, (∀ᶠ v in 𝓝 t, S.defined r (Function.update env r.x v) r.body) →
    S.WrittenResultAt I P r env t → ∀ c ∈ r.conditions, S.condition env c

/-- The proof of necessity for an `exact, proved` range. -/
def CalculusRule.ExactConditionRange (r : CalculusRule) (hs : List HeadSemantics) : Domain → Prop
  | .real => ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs →
      (CoverageReading.real E).ConditionsNecessary (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) r
  | .complex => ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
      (CoverageReading.complex E).ConditionsNecessary (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) r
  | .boolean => False

end OSR.Calculus
