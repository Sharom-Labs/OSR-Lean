module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Identity
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def inertSourceFunction (name : String) : Expr := .fn name (.args [.var "x"])

def inertScaledPower : Expr := .pow (.app2 .mul (.var "a") (inertSourceFunction "v")) (.var "p")

def inertNestedPower : Expr := .pow (.pow (inertSourceFunction "v") (.var "m")) (.var "p")

/-- Pull out the entire original power when its inner function is constant. -/
def rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAtConstantBase : CalculusRule :=
  { rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting with
    id := "integration.rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAtConstantBase"
    result := .app2 .mul inertScaledPower (.var "I1")
    integrals := [("I1", inertSourceFunction "u")]
    conditions := [.pred Heads.constant.sym "x" (.args [inertSourceFunction "v"]) (.args [])] }

/-- Pull out the original nested power without flattening it on a branch cut. -/
def rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAtConstantBase : CalculusRule :=
  { rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting with
    id := "integration.rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAtConstantBase"
    result := .app2 .mul inertNestedPower (.var "I1")
    integrals := [("I1", inertSourceFunction "u")]
    conditions := [.pred Heads.constant.sym "x" (.args [inertSourceFunction "v"]) (.args [])] }

def rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAtConstantBase.heads : List HeadSemantics := [Heads.constant]

def rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAtConstantBase.heads : List HeadSemantics := [Heads.constant]

private theorem constant_power_factor (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex [Heads.constant])
    (B : Expr) (hB : B = inertScaledPower ∨ B = inertNestedPower) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ReductionHoldsForAllExponents I P "x"
      [.pred Heads.constant.sym "x" (.args [inertSourceFunction "v"]) (.args [])]
      (.app2 .mul (inertSourceFunction "u") B) (.app2 .mul B (.var "I1")) [("I1", inertSourceFunction "u")] := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hcst := hE _ (List.mem_singleton.2 rfl) _ rfl
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  have hp := hc _ (List.mem_singleton.2 rfl)
  have hv : ∀ v, I.ext.fn "v" [v] = I.ext.fn "v" [t] := fun v => by
    have h := (hcst _ _).1 hp.2.2
    exact (h v t).2
  let K := evalWithPowers I P (Function.update env "x" t) B
  refine ⟨fun _ => K, hasDerivAt_const t K, ?_, ?_⟩
  · exact mul_comm _ _
  · filter_upwards [hF] with v h
    refine ⟨h.1, fun w => ?_⟩
    rcases hB with rfl | rfl
    all_goals
      simp only [K, inertScaledPower, inertNestedPower, inertSourceFunction, evalWithPowers,
        evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
        Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
        Function.update_of_ne (by decide : "a" ≠ "I1"), Function.update_of_ne (by decide : "p" ≠ "x"),
        Function.update_of_ne (by decide : "p" ≠ "I1"), Function.update_of_ne (by decide : "m" ≠ "x"),
        Function.update_of_ne (by decide : "m" ≠ "I1"), Function.update_of_ne (by decide : "x" ≠ "I1")]
      exact ⟨h.2, by rw [hv v]⟩

theorem rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAtConstantBase_holds_complex :
    rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAtConstantBase.HoldsForAllExponentsWithHeads
      rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAtConstantBase.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAtConstantBase.heads,
    AllHeadsHaveMeaning, Heads.constant], fun E hE => constant_power_factor E hE _ (.inl rfl)⟩

theorem rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAtConstantBase_holds_complex :
    rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAtConstantBase.HoldsForAllExponentsWithHeads
      rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAtConstantBase.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAtConstantBase.heads,
    AllHeadsHaveMeaning, Heads.constant], fun E hE => constant_power_factor E hE _ (.inr rfl)⟩

end OSR.Rubi
