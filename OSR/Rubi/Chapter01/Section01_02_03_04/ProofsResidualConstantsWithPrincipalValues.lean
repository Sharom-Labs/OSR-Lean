module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules015To099
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsResidualConstants

@[expose] public section
noncomputable section

/-! # Principal powers of the constant weights in the residual reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private def remainderTerm : Expr := .fn "r" (.args [.var "m", .var "n"])

private def residualBody (linearTerm : Bool) : Expr :=
  let X := Expr.pow (.var "x") (.var "n")
  let lin := Expr.app2 .add (.var "d") (.app2 .mul (.var "e") X)
  let low := if linearTerm then Expr.app2 .add (.var "a") (.app2 .mul (.var "b") X) else .var "a"
  let quad := Expr.app2 .add low (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))
  .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow lin (.var "q"))) (.pow quad (.var "p"))

private theorem residual_body_replaced {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    {r : CalculusRule} {F : Expr} (hs : r.shape = .antiderivRec)
    (h : ∀ env, (∀ c ∈ r.conditions, C env c) → ∀ v,
      let ρ := Function.update env r.x v
      (D ρ r.body ↔ D ρ F) ∧ evalWithPowers I P ρ r.body = evalWithPowers I P ρ F) :
    r.HoldsOnDomain I P D C r.body ↔ r.HoldsOnDomain I P D C F := by
  simp only [CalculusRule.HoldsOnDomain, hs]
  constructor <;> intro H env hc t ht
  · simpa only [(h env hc t).2] using H env hc t (ht.mono fun v hv => (h env hc v).1.mpr hv)
  · rw [(h env hc t).2]
    exact H env hc t (ht.mono fun v hv => (h env hc v).1.mp hv)

private def normalizedResidual15 : CalculusRule := { rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction with body := residualBody true }

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_complex :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads .complex := by
  have hs := rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_off_all_cuts.1
  have H : normalizedResidual15.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads .complex := by
    refine holdsForAllExponentsWithHeads_of_turned_of_integers [remainderTerm] (by decide)
      (fun E env hc _ v hv => by
        obtain rfl := List.mem_singleton.1 hv
        exact exists_integer_of_int (E := E) (hc (.int remainderTerm) List.mem_cons_self))
      hs (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 => ?_
    change ReductionHoldsForAllExponents _ _ "x" rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.conditions
      (residualBody true) rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.result rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.integrals
    refine (residual_body_replaced (r := rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction) rfl ?_).mp
      (rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1))
    intro env hc v
    have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
    change env "n2" = 2 * env "n" at hn
    simp [residualBody, rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction, DefinedWithPowers, evalWithPowers, Expr.closed, hn]
  refine ⟨hs, fun E hE => ⟨fun h => absurd rfl h, ⟨(fun _ _ _ _ _ he => False.elim (List.not_mem_nil he)), ?_⟩⟩⟩
  refine (residual_body_replaced (r := rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction) (F := residualBody true) rfl ?_).mpr (H.2 E hE).2.2
  intro env hc v
  have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
  change env "n2" = 2 * env "n" at hn
  simp [residualBody, rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction, HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, hn]

private def normalizedResidual16 : CalculusRule := { rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction with body := residualBody false }

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_complex :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads .complex := by
  have hs := rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_off_all_cuts.1
  have H : normalizedResidual16.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads .complex := by
    refine holdsForAllExponentsWithHeads_of_turned_of_integers [remainderTerm] (by decide)
      (fun E env hc _ v hv => by
        obtain rfl := List.mem_singleton.1 hv
        exact exists_integer_of_int (E := E) (hc (.int remainderTerm) List.mem_cons_self))
      hs (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 => ?_
    change ReductionHoldsForAllExponents _ _ "x" rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.conditions
      (residualBody false) rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.result rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.integrals
    refine (residual_body_replaced (r := rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction) rfl ?_).mp
      (rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1))
    intro env hc v
    have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
    change env "n2" = 2 * env "n" at hn
    simp [residualBody, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction, DefinedWithPowers, evalWithPowers, Expr.closed, hn]
  refine ⟨hs, fun E hE => ⟨fun h => absurd rfl h, ⟨(fun _ _ _ _ _ he => False.elim (List.not_mem_nil he)), ?_⟩⟩⟩
  refine (residual_body_replaced (r := rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction) (F := residualBody false) rfl ?_).mpr (H.2 E hE).2.2
  intro env hc v
  have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
  change env "n2" = 2 * env "n" at hn
  simp [residualBody, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction, HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, hn]

private def normalizedResidual17 : CalculusRule := { rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction with body := residualBody true }

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_complex :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads .complex := by
  have hs := rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_off_all_cuts.1
  have H : normalizedResidual17.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads .complex := by
    refine holdsForAllExponentsWithHeads_of_turned_of_integers [remainderTerm] (by decide)
      (fun E env hc _ v hv => by
        obtain rfl := List.mem_singleton.1 hv
        exact exists_integer_of_int (E := E) (hc (.int remainderTerm) List.mem_cons_self))
      hs (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 => ?_
    change ReductionHoldsForAllExponents _ _ "x" rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.conditions
      (residualBody true) rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.result rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.integrals
    refine (residual_body_replaced (r := rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction) rfl ?_).mp
      (rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1))
    intro env hc v
    have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
    change env "n2" = 2 * env "n" at hn
    simp [residualBody, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction, DefinedWithPowers, evalWithPowers, Expr.closed, hn]
  refine ⟨hs, fun E hE => ⟨fun h => absurd rfl h, ⟨(fun _ _ _ _ _ he => False.elim (List.not_mem_nil he)), ?_⟩⟩⟩
  refine (residual_body_replaced (r := rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction) (F := residualBody true) rfl ?_).mpr (H.2 E hE).2.2
  intro env hc v
  have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
  change env "n2" = 2 * env "n" at hn
  simp [residualBody, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction, HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, hn]

private def normalizedResidual18 : CalculusRule := { rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction with body := residualBody false }

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_complex :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads .complex := by
  have hs := rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_off_all_cuts.1
  have H : normalizedResidual18.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads .complex := by
    refine holdsForAllExponentsWithHeads_of_turned_of_integers [remainderTerm] (by decide)
      (fun E env hc _ v hv => by
        obtain rfl := List.mem_singleton.1 hv
        exact exists_integer_of_int (E := E) (hc (.int remainderTerm) List.mem_cons_self))
      hs (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 => ?_
    change ReductionHoldsForAllExponents _ _ "x" rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.conditions
      (residualBody false) rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.result rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.integrals
    refine (residual_body_replaced (r := rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction) rfl ?_).mp
      (rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1))
    intro env hc v
    have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
    change env "n2" = 2 * env "n" at hn
    simp [residualBody, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction, DefinedWithPowers, evalWithPowers, Expr.closed, hn]
  refine ⟨hs, fun E hE => ⟨fun h => absurd rfl h, ⟨(fun _ _ _ _ _ he => False.elim (List.not_mem_nil he)), ?_⟩⟩⟩
  refine (residual_body_replaced (r := rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction) (F := residualBody false) rfl ?_).mpr (H.2 E hE).2.2
  intro env hc v
  have hn := (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2.2
  change env "n2" = 2 * env "n" at hn
  simp [residualBody, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction, HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, hn]

/-- All four reductions apply with the negative constant under the cube root of the weight. -/
theorem residual_constants_principal_instance :
    let E : HeadInterpretation ℂ := { FieldInterpretation.complex.ext with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun k => if k = "a" then 1/2 else if k = "c" then -1 else if k = "n2" then 2
      else if k = "p" then 1/3 else if k = "q" then 1/2 else if k = "x" then 1/4 else 1
    ∀ r ∈ [rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
        rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction,
        rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
        rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction],
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables env r.body := by
  dsimp only
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    norm_num [rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
      rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction,
      rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
      rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers,
      Expr.args, Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex,
      Complex.slitPlane, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, Complex.one_cpow,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.intCast_re, Complex.intCast_im,
      intValue?_eq_some_iff]

end OSR.Rubi
