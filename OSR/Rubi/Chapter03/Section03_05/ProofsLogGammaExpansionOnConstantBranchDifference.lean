module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Derivative
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_05.StatedRule044
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.RewrittenFunctions

@[expose] public section
noncomputable section

/-! The log-gamma expansion differentiates the branch difference, not its argument. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Section03_05

abbrev gammaV : Expr := .head ⟨"hypergeo0", "gamma"⟩ (.args [.fn "v" (.args [.var "x"])])

abbrev logGammaV : Expr := .head ⟨"rubi1", "LogGamma"⟩ (.args [.fn "v" (.args [.var "x"])])

abbrev gammaLogDifference : Expr := .app2 .add (.app1 .ln gammaV) (.app2 .mul (.int (-1)) logGammaV)

/-- The difference must have a value and a zero derivative on the written source neighborhoods. -/
def gammaLogDifferenceStationary (F : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [.app2 .mul (.int 0) F,
    .bind ⟨"calculus1", "diff"⟩ "x" (.args [gammaLogDifference]) (.args [.var "x"])]) .nil

/-- Shifting the arbitrary first antiderivative by a constant isolates the branch difference.
    If the printed expansion is valid for every choice of primitives, its derivative must vanish. -/
theorem stationary_of_log_gamma_expansion {d p q : ℂ → ℂ} {t a b c : ℂ}
    (hp : HasDerivAt p a t) (hq : HasDerivAt q b t)
    (h : ∀ P Q : ℂ → ℂ, HasDerivAt P a t → HasDerivAt Q b t →
      HasDerivAt (fun x => d x * P x + Q x) c t) : HasDerivAt d 0 t := by
  have h1 := h _ _ (hp.add_const 1) hq
  have h2 := h _ _ hp hq
  exact ((h1.fun_sub h2).congr_of_eventuallyEq (.of_forall fun x => by dsimp; ring)).congr_deriv (sub_self c)

end Section03_05

open Section03_05

/-- Preserve the literal expansion wherever its branch difference is locally constant. -/
def rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference : CalculusRule :=
  { rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion with
    id := "integration.rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:31"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.fn "v" (.args [(.var "x")]))]))))), (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .add (.app1 .ln (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.fn "v" (.args [(.var "x")]))]))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.fn "v" (.args [(.var "x")]))]))))]) (.args [(.var "x")]))]) (.args [])] }

noncomputable def rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference.heads : List HeadSemantics :=
  [Heads.gamma, Heads.logGamma, Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference_holds_complex :
    rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference.HoldsForAllExponentsWithHeads
      rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference.heads,
    Heads.gamma, Heads.logGamma, Heads.derivative, Heads.rewrites, Heads.rewritesSymbol],
    fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference.heads]) hE
  have hG := hR _ _ (hc _ List.mem_cons_self).2.2 t (hF.mono fun _ hv => ⟨trivial, hv⟩)
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    rd.val, rd.dom, hlog, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hF hG ⊢
  obtain ⟨hu, _, _⟩ := hF
  obtain ⟨⟨_, dom, hD⟩, hval⟩ := hG
  have hD0 := hD.self_of_nhds.hasDerivAt.congr_deriv hval.self_of_nhds.symm
  refine ⟨⟨hu, dom.2⟩, fun Φ hΦ hΨ => ⟨dom, ?_⟩⟩
  refine ((hD0.fun_mul hΦ).fun_add hΨ).congr_deriv ?_
  ring

private noncomputable def constantGammaHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"hypergeo0", "gamma"⟩, Heads.gamma.complex.get (by rfl)),
      (⟨"rubi1", "LogGamma"⟩, Heads.logGamma.complex.get (by rfl)),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning), (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => 3, fnDefined := fun _ _ => True }

/-- `v=3` satisfies the condition even though it is nowhere nonconstant. -/
example :
    let I := FieldInterpretation.complex.withHeadInterpretation constantGammaHeads
    let P := PowerExtension.complexWithHeads constantGammaHeads
    let r := rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have hdom : ∀ n : ℕ, (3 : ℂ) ≠ -n := fun n h => by
    have hR := congrArg Complex.re h
    norm_num at hR
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hg : Complex.Gamma 3 ≠ 0 := Complex.Gamma_ne_zero hdom
  simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansionOnConstantBranchDifference,
    rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion, gammaLogDifferenceStationary,
    constantGammaHeads, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedSomewhereWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, Expr.args,
    DefinedArguments, evalArguments, DefinedSomewhere, Defined, eval, evalBodies, evalBodiesAsFunctions,
    Heads.rewritesSymbol, Heads.rewritesMeaning, Heads.derivativeMeaning, Heads.gamma, Heads.logGamma,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    hdom, hs, hg]
  dsimp [Option.get]
  simp [hdom, hs, hg]

end OSR.Rubi
