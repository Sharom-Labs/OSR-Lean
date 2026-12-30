module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.Toolkit.RewrittenFunctions
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ExponentialRules
import OSR.FractionalPower.WithExt

import OSR.Rubi.Chapter02.Section02_03.ProofsRules059To091AndUnreleasedRule107OfExpOfSquareOfLinearInLogOfLinearPowerByRewriting


@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes Filter Topology

namespace Section02_03

abbrev nestedAffineSource : Expr := rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.body
abbrev flattenedAffinePower : Expr :=
  .pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m"))
abbrev zeroFlattenedPower : Expr := .app2 .mul (.int 0) flattenedAffinePower
end Section02_03

open Section02_03

/-- For a defined source, the literal residual is defined exactly when the
flattened power is defined. The other two factors are unchanged. -/
theorem flattened_affine_residual_defined_iff (E : HeadInterpretation ℝ) (env : String → ℝ)
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env nestedAffineSource) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env
        rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.integrals.head!.2 ↔
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env flattenedAffinePower := by
  exact ⟨fun hd => hd.1.2, fun hd => ⟨⟨h.1.1, hd⟩, h.2⟩⟩

/-- The written residual needs the flattened power on every defined source neighborhood.
Unlike the parameter guard, this condition also works when the written source already forces
its affine base to be positive. -/
def rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower : CalculusRule :=
  { rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting with
    id := "integration.rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:107"
    conditions := [zeroOnSource nestedAffineSource zeroFlattenedPower] }

noncomputable def rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower.heads : List HeadSemantics :=
  [Heads.rewrites]

theorem rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower_holds_real :
    rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower.HoldsForAllExponentsWithHeads
      rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower.heads,
    Heads.rewrites], fun E hE env hc t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let F' := Expr.app2 .add nestedAffineSource zeroFlattenedPower
  have R : IsRestrictionOffBranchCuts I P nestedAffineSource F' [] := by
    refine ⟨fun _ => ?_, fun _ h => ⟨h.1, by simp⟩⟩
    simp [F', zeroFlattenedPower, evalWithPowers]
  have rd := reads_rewrites_real (by simp [rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower.heads]) hE
  have hD := zero_on_source rd (hc (zeroOnSource nestedAffineSource zeroFlattenedPower) (by simp [rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower])) hF
  have hF' : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F' :=
    hF.mp (hD.mono fun _ hD hF => ⟨hF, hD.1⟩)
  have H := rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) R
    (cs := []) (fun env _ v h => by
      simpa [evalWithPowers, Function.update] using h.2.2.2.2.resolve_left (by simp [Expr.closed]))
  have hv := H env (by simp) t hF'
  refine ⟨hv.1, fun Φ hΦ => ?_⟩
  have h := hv.2 Φ hΦ
  exact ⟨h.1, h.2.congr_deriv (R.val _)⟩

/-- For `d=F=w=1`, `e=0`, `k=2`, `m=1/4`, the flattened order is
nonintegral, but the base is positive on the whole written source. -/
example :
    let E : HeadInterpretation ℝ := { HeadInterpretation.ofList [(Heads.rewritesSymbol, Heads.rewritesMeaning)] with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then 0 else if s = "k" then 2 else if s = "m" then 1 / 4 else 1
    (∀ c ∈ rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env nestedAffineSource := by
  norm_num [rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingOnDefinedFlattenedPower, nestedAffineSource,
    rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting, zeroOnSource, zeroFlattenedPower, flattenedAffinePower,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
    evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers,
    HeadInterpretation.ofList, lookupMeaning, Heads.rewritesSymbol, Heads.rewritesMeaning,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, Expr.args]

end OSR.Rubi
