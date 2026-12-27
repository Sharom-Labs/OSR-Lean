module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.VariesQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: a locally constant factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
/-- `rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting` with `arctan(a + b x)` in the remaining integral, where RUBI has `arctan(a x)`, for a function `u`. -/
def rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected : CalculusRule := {rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting with
  id := rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.id ++ "Corrected"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
      (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))]}

noncomputable def rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.heads : List HeadSemantics := []

/-- The factor `(c + d x + e x²)^p/(1 + (a + b x)²)^p` is locally constant. -/
theorem rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.conditions rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.body F' [((.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))), .var "p")]) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.conditions F' rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.result rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected, rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting] at hc hF ⊢
  slope_values [rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n at *
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨⟨hu, hU⟩, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have Z0 := L.pow.ne_zero _ _ hz
  have y0 := L.alg.ne_zero _ _ hz
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : b ^ 2 * (c + d * x + e * x ^ 2) = e * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) := by
      linear_combination h2 + b * x * h1
    have e2 : (d + 2 * e * x) * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) -
        (2 * a * b + 2 * b ^ 2 * x) * (c + d * x + e * x ^ 2) = 0 := by
      refine (mul_eq_zero.1 (?_ : b * _ = 0)).resolve_left b0
      linear_combination (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) * h1 - (2 * a + 2 * b * x) * e1
    generalize c + d * x + e * x ^ 2 = U at *
    generalize 1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2 = Z at *
    field_simp
    linear_combination p * e2
  · generalize P.pow (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) p = r at *
    field_simp

theorem rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected_holds_real : rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.heads], fun E _ => rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected]
      exact .inl (by nlinarith [sq_nonneg (env "a" + env "b" * x)]))⟩

/-- Off the branch cut of `(1 + (a + b x)²)^p`, over ℂ. -/
theorem rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected_holds_complex : rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected.heads])
    (fun E => branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => by
      slope_values [rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected] at hc
      obtain rfl := List.mem_singleton.1 he
      have h1 : ∀ v : ℂ, HasDerivAt (fun v => v) 1 v := hasDerivAt_id'
      refine ⟨.of_forall fun v => ?_, ((hasNonzeroDerivativeNear_quadratic (b := 2 * env "a" * env "b")
        (c := env "b" ^ 2) (⟨fun _ => 1, .of_forall fun v => ⟨h1 v, one_ne_zero⟩⟩ : HasNonzeroDerivativeNear t fun v => v)
        (.of_forall fun v => (h1 v).differentiableAt)
        (.inr (pow_ne_zero 2 hc.2.2))).const_add (1 + env "a" ^ 2)).congr fun v => ?_⟩ <;>
        slope_values [AllConditionsHold]
      ring)
    (.inl rfl)
    fun E => rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp))

/-- `rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting` with `arctan(1/(a + b x))` in the remaining integral, where RUBI has `arctan(1/(a x))`, for a function `u`. -/
def rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected : CalculusRule := {rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting with
  id := rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting.id ++ "Corrected"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
      (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))]}

noncomputable def rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.heads : List HeadSemantics := []

/-- The factor `(c + d x + e x²)^p/(1 + (a + b x)²)^p` is locally constant. -/
theorem rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.conditions rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.body F' [((.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))), .var "p")]) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.conditions F' rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.result rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected, rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewriting] at hc hF ⊢
  slope_values [rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n at *
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨⟨hu, hU⟩, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have Z0 := L.pow.ne_zero _ _ hz
  have y0 := L.alg.ne_zero _ _ hz
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have e1 : b ^ 2 * (c + d * x + e * x ^ 2) = e * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) := by
      linear_combination h2 + b * x * h1
    have e2 : (d + 2 * e * x) * (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) -
        (2 * a * b + 2 * b ^ 2 * x) * (c + d * x + e * x ^ 2) = 0 := by
      refine (mul_eq_zero.1 (?_ : b * _ = 0)).resolve_left b0
      linear_combination (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) * h1 - (2 * a + 2 * b * x) * e1
    generalize c + d * x + e * x ^ 2 = U at *
    generalize 1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2 = Z at *
    field_simp
    linear_combination p * e2
  · generalize P.pow (1 + a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2) p = r at *
    field_simp

theorem rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected_holds_real : rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.heads], fun E _ => rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x _ _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected]
      exact .inl (by nlinarith [sq_nonneg (env "a" + env "b" * x)]))⟩

/-- Off the branch cut of `(1 + (a + b x)²)^p`, over ℂ. -/
theorem rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected_holds_complex : rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.HoldsForAllExponentsWithHeads rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected.heads])
    (fun E => branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => by
      slope_values [rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected] at hc
      obtain rfl := List.mem_singleton.1 he
      have h1 : ∀ v : ℂ, HasDerivAt (fun v => v) 1 v := hasDerivAt_id'
      refine ⟨.of_forall fun v => ?_, ((hasNonzeroDerivativeNear_quadratic (b := 2 * env "a" * env "b")
        (c := env "b" ^ 2) (⟨fun _ => 1, .of_forall fun v => ⟨h1 v, one_ne_zero⟩⟩ : HasNonzeroDerivativeNear t fun v => v)
        (.of_forall fun v => (h1 v).differentiableAt)
        (.inr (pow_ne_zero 2 hc.2.2))).const_add (1 + env "a" ^ 2)).congr fun v => ?_⟩ <;>
        slope_values [AllConditionsHold]
      ring)
    (.inl rfl)
    fun E => rubi05_03_06Rule077FunctionTimesQuadraticPowerTimesExpOfArccotOfLinearRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp))

end

end OSR.Rubi
