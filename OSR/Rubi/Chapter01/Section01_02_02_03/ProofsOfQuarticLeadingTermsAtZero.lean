module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Written quartic reductions and a division-free split of the quadratic factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

/-- The weighted divisor is already positive with the written real order tests. -/
theorem Section01_02_02_03.leading_order_divisor_real {p q : ℝ} {k : ℤ}
    (hp : p = k) (hpos : 0 < p) (hq : -1 ≤ q) : 4 * p + 2 * q + 1 ≠ 0 := by
  have hk : (0 : ℤ) < k := by exact_mod_cast (hp ▸ hpos)
  have hk' : (1 : ℝ) ≤ p := by rw [hp]; exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  linarith

/-- The written complex order tests give the same bound on the real part. -/
theorem Section01_02_02_03.leading_order_divisor_complex {p q : ℂ} {k : ℤ}
    (hp : p = k) (hpos : FieldInterpretation.complex.lt 0 p)
    (hq : FieldInterpretation.complex.lt (-1) q ∨ q = -1) : 4 * p + 2 * q + 1 ≠ 0 := by
  have hp' : p.re = (k : ℝ) := by simpa using congrArg Complex.re hp
  have hpos' : 0 < p.re := by simpa using hpos.2.2
  have hq' : -1 ≤ q.re := by
    rcases hq with ht | rfl
    · exact le_of_lt (by simpa using ht.2.2)
    · simp
  intro hz
  apply leading_order_divisor_real hp' hpos' hq'
  simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hz

/-- The written result and residuals on the source domain, with the written selectors. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:15"
    excluded := []
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "p"),
      .gt (.var "p") (.int 0),
      .ge (.var "q") (.int (-1)),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone
  · real_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hU : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 2 + v ^ 2 + v ^ 4 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hU, hQ] with v hU hQ
    real_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · real_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone.2.2
  · complex_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hU : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ v : ℂ in 𝓝 0, 2 + v ^ 2 + v ^ 4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hU, hQ] with v hU hQ
    complex_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · complex_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Split the binomial without a total-degree divisor or a source-point exclusion. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted with
    id := "integration.rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction"}
    (.left .factor (.pow (.app2 .add (binomial "a" "b" (.pow (.var "x") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) "d" "e" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split covers the full written real source domain. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split covers the full written complex source domain. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written result and residuals on the source domain, with the written selectors. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
    id := "integration.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:16"
    excluded := []
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "p"),
      .gt (.var "p") (.int 0),
      .ge (.var "q") (.int (-1)),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone
  · real_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hU : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 2 + v ^ 4 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hU, hQ] with v hU hQ
    real_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · real_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone.2.2
  · complex_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hU : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ v : ℂ in 𝓝 0, 2 + v ^ 4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hU, hQ] with v hU hQ
    complex_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · complex_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Split the binomial without a total-degree divisor or a source-point exclusion. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted with
    id := "integration.rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction"}
    (.left .factor (.pow (binomial "a" "c" (.pow (.var "x") (.int 4))) (.var "p"))) "d" "e" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split covers the full written real source domain. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split covers the full written complex source domain. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
