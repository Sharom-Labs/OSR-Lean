module

public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_02_01_07.ProofsWrittenWeightedCofactors
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.PolynomialQuadraticOrderSplitting
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Split the integral part of the quadratic order without imposing new cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology WrittenWeightedCofactors

namespace WrittenWeightedOrderSplit

abbrev Q := add (add (v "a") (mul (v "b") x)) (mul (v "c") (pw x (z 2)))
abbrev k := Expr.fn "k" (.args [v "p"])

end WrittenWeightedOrderSplit

open WrittenWeightedOrderSplit

/-- Restore the written noninteger selection and retain the displayed prefactor and residual. -/
def rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten : CalculusRule :=
  { rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting with
    id := rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.id ++ "AsWritten"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (v "p"), .or (.nint (v "m")) (.ge (z 0) (v "m")),
      .ne (v "e") (z 0), .ne (v "m") (z 0), .ne (v "b") (z 0), .ne (v "c") (z 0), .int k]
    offCutComplex := [] }

noncomputable def rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Keep the fractional part on the original quadratic; factor only its integer order. -/
def rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit : CalculusRule :=
  { rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten with
    id := rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting.id ++ "ByIntegerOrderSplit"
    result := v "I1"
    integrals := [("I1", mul (mul (mul (pw L (add (v "m") k)) (pw C k)) (pw Q (add (v "p") (mul (z (-1)) k)))) W)] }

noncomputable def rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit.heads : List HeadSemantics := [Heads.isPolynomial]

private theorem split_integer_order {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (law : InterpretationLaws I P)
    {a b c d e m p t : K} (he : e ≠ 0) (hr : c*d^2 - b*d*e + a*e^2 = 0)
    (j : ℤ) (hL : P.powDefined (d+e*t) m) (hQ : P.powDefined (a+b*t+c*t^2) p) :
    let u := d+e*t
    let q := a+b*t+c*t^2
    let w := (b*e + -(c*d) + c*e*t) * (e^2)⁻¹
    P.powDefined u (m+j) ∧ P.powDefined w j ∧ P.powDefined q (p-j) ∧
      P.pow u (m+j) * P.pow w j * P.pow q (p-j) = P.pow u m * P.pow q p := by
  dsimp
  let u := d+e*t
  let q := a+b*t+c*t^2
  let w := (b*e + -(c*d) + c*e*t) * (e^2)⁻¹
  change P.powDefined u (m+j) ∧ P.powDefined w j ∧ P.powDefined q (p-j) ∧
    P.pow u (m+j) * P.pow w j * P.pow q (p-j) = P.pow u m * P.pow q p
  have hf : q = u*w := by
    dsimp [q, u, w]
    field_simp
    linear_combination AffineQuadraticResonance.common_root_factor hr t
  have hq : q ≠ 0 := law.pow.ne_zero _ _ hQ
  have hw : w ≠ 0 := fun h => hq (by rw [hf, h, mul_zero])
  obtain ⟨hm, hv⟩ := law.pow_shift_int (q := m+j) hL j rfl
  obtain ⟨hn, hz⟩ := law.pow_shift_int (q := p-j) hQ (-j) (by simp [sub_eq_add_neg])
  obtain ⟨hc, hc'⟩ := law.pow_eq_of_zpow_eq (v := w) (e := (j : K)) (r := w^j) j hw rfl rfl
  refine ⟨hm, hc, hn, ?_⟩
  rw [hv, hc', hz, mul_assoc (P.pow u m), ← mul_zpow, ← hf, zpow_neg]
  calc
    P.pow u m * q^j * (P.pow q p * (q^j)⁻¹) = P.pow u m * P.pow q p * (q^j * (q^j)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (zpow_ne_zero _ hq), mul_one]

private theorem slope_order_split {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (law : InterpretationLaws I P) :
    let r := rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  refine law.reductionHolds_of_linear_combination (by decide) fun env hc t h => ?_
  simp [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, Function.update] at hc h ⊢
  obtain ⟨_, _, hr, _, _, he, _, _, _, hk⟩ := hc
  have hr' : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    linear_combination hr
  obtain ⟨hd, j, hj⟩ := hk
  obtain ⟨hm, hp, hq, hv⟩ := split_integer_order law he hr' j h.1.1 h.2
  rw [hj]
  exact ⟨⟨⟨⟨⟨hd, hm⟩, ⟨he, hd, hp⟩⟩, ⟨hd, by simpa [sub_eq_add_neg] using hq⟩⟩, h.1.2⟩,
    by simpa [sub_eq_add_neg] using congrArg (fun y => y * I.ext.fn "Pq" [t]) hv |>.trans (by ring)⟩

/-- The corrected complex residual introduces no new fractional-power base. -/
theorem rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit.heads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit .complex :=
  .of_off_all_cuts rfl ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit.heads, Heads.isPolynomial],
    fun E _ => slope_order_split (InterpretationLaws.complexWithHeads E)⟩

private def orderSample (s : String) : ℂ :=
  if s = "d" ∨ s = "a" then 0 else if s = "p" then 1/2 else if s = "m" then -1 else 1

private def orderModel : HeadInterpretation ℂ :=
  { polynomialsEqualOne ℂ with fn := fun f _ => if f = "Pq" then 1 else 0 }

private theorem orderModel_admits : orderModel.Admits HeadSemantics.complex rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten.heads := by
  intro h hh m hm
  obtain rfl := List.mem_singleton.1 hh
  obtain rfl := Option.some.inj hm
  exact fun _ _ => .rfl

local macro "read_order_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| complex_defined [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten, rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewriting, orderSample, orderModel,
    CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    polynomialsEqualOne, functionsEqualOne, Heads.IsPolynomialFunction, one_half_ne_int,
    evalBodiesAsFunctionsWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, Expr.args, $ts,*])

private theorem order_sample_source :
    (CoverageReading.complex orderModel).SourceAt rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten orderSample 1 := by
  constructor
  · read_order_sample []
    exact ⟨1, fun t => by read_order_sample []⟩
  have ht : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  have hq : ∀ᶠ t : ℂ in 𝓝 1, t+t^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun t : ℂ => t+t^2) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  filter_upwards [ht, hq] with t h₁ h₂
  read_order_sample [h₁, h₂, Complex.slitPlane_ne_zero h₁, Complex.slitPlane_ne_zero h₂]

/-- `m = -1` and `p = 1/2` satisfy both order selectors; `a/d` is still undefined. -/
theorem rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten.heads rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten .complex := by
  intro h
  have h' := holdsOnDomain_body_of_holdsForAllExponentsWithHeads h ⟨rfl, rfl⟩ orderModel_admits
  apply not_holdsOnDomain_of_reduction_residual_undefined
    (r := rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten) rfl orderSample 1 order_sample_source.1 order_sample_source.2
    _ (List.mem_cons_self ..) ?_ h'
  read_order_sample []

/-- All written source points admit the cut-preserving integer-order split. -/
theorem rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAsWritten.heads [rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit] .complex := by
  refine ⟨by simp, ?_, ⟨_, orderSample, 1, orderModel_admits, order_sample_source⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_02_01_07Rule019LinearPowerTimesPolynomialTimesQuadraticPowerRewritingByIntegerOrderSplit, by simp, h.1, h.2⟩

end OSR.Rubi
