module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerNewPowers
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section
noncomputable section

/-! # Removing the cut of the new power of `x` in the quadratic rewriting rule -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def quadraticTwiceExponent : Expr := .app2 .mul (.int 2) (.var "p")

/-- The power of `x` in the residual integral only needs `2p` to be an integer
for its cut to disappear. The domain of `(b*x²)^p` itself is unchanged. -/
def rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_02_01Rule001XPowerRewriting with
  id := rubi01_01_02_01Rule001XPowerRewriting.id ++ "IntegralXPowers"
  conditions := rubi01_01_02_01Rule001XPowerRewriting.conditions ++ [.int quadraticTwiceExponent]
  offCutComplex := [] }

noncomputable def rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers.heads : List HeadSemantics :=
  rubi01_01_02_01Rule001XPowerRewriting.heads

private theorem integral_x_powers_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers.conditions
      rubi01_01_02_01Rule001XPowerRewriting.body rubi01_01_02_01Rule001XPowerRewriting.body [(.var "x", quadraticTwiceExponent)]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers.conditions
      rubi01_01_02_01Rule001XPowerRewriting.body rubi01_01_02_01Rule001XPowerRewriting.result rubi01_01_02_01Rule001XPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ rfl (by decide) fun env hc x hN hz => ?_
  simp only [rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers, rubi01_01_02_01Rule001XPowerRewriting,
    List.cons_append, List.nil_append, AllConditionsHold, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hc
  have hk := hc.1
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, quadraticTwiceExponent] at hz
  slope_values [rubi01_01_02_01Rule001XPowerRewriting] at hk hF hz ⊢
  generalize env "b" = b, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hk
  subst hj1
  have hx : P.powDefined x (2*p) := by grind
  have hu : P.powDefined (b*x^2) p := by grind
  have hx0 := L.pow.ne_zero _ _ hx
  have hu0 := L.pow.ne_zero _ _ hu
  have hb : b ≠ 0 := fun he => hu0 (by simp [he])
  have hd := (L.defined_two_sub_int j1).2 hx
  have hd' := (L.defined_sub_int j1).2 hu
  have hbj := L.pow.int_defined b j1 hb
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · rw [L.pow.pow_int, L.pow_sub_int hu0, L.pow_two_sub_int hx0, mul_zpow, pow_zpow_comm]
    field_simp [hb, hx0, L.pow.ne_zero _ _ hx]
    exact (div_eq_iff ((show PowerEquals P x (2*p) (P.pow x (2*p)) from ⟨hx, rfl⟩).ne_zero L)).2 rfl

/-- The integer powers need no cut, including at negative real `x`. -/
theorem rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers_holds_complex : rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads
      rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers.heads, rubi01_01_02_01Rule001XPowerRewriting.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers.conditions
      rubi01_01_02_01Rule001XPowerRewriting.body rubi01_01_02_01Rule001XPowerRewriting.body [(.var "x", quadraticTwiceExponent)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hF z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hd := hF.self_of_nhds
    simp only [rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers, rubi01_01_02_01Rule001XPowerRewriting,
      List.cons_append, List.nil_append, AllConditionsHold, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, ConditionHolds] at hc
    have hi := hc.2
    slope_values [rubi01_01_02_01Rule001XPowerRewriting] at hd
    simp only [TermIsDefined, exprValue, quadraticTwiceExponent, Function.update_self, Function.update_of_ne (by decide : "p" ≠ "x"),
      String.reduceEq, not_false_eq_true] at hi ⊢
    refine ⟨fun h => L.pow.ne_zero _ _ hd (by rw [h]; simp [PowerExtension.complexWithHeads]), ?_⟩
    obtain ⟨k, hk⟩ := hi.1.2
    exact ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩
  exact integral_x_powers_holds L hB

/-- A point on the former cut with `p = 3/2` and `k(p) = 1`. -/
theorem rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers_instance :
    let R := rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun key => if key = "p" then 3/2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      (∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) R.body) := by
  dsimp only
  constructor
  · simp [rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers, rubi01_01_02_01Rule001XPowerRewriting,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, quadraticTwiceExponent]
    constructor
    · exact ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
    · exact ⟨3, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  · have h : ContinuousAt (fun z : ℂ => z ^ 2) (-1) := by fun_prop
    have hn : ∀ᶠ z in 𝓝 (-1 : ℂ), z ^ 2 ∈ Complex.slitPlane :=
      h.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hn] with z hz
    simpa [rubi01_01_02_01Rule001XPowerRewritingIntegralXPowers, rubi01_01_02_01Rule001XPowerRewriting,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Function.update, zpow_ofNat] using
      (Or.inl hz : z ^ 2 ∈ Complex.slitPlane ∨ _)

end OSR.Rubi
