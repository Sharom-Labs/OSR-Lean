module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Integration by parts without distributing a power over a scaled variable -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

namespace UnscaledParts

def scaledVariable : Expr := .app2 .mul (.var "d") (.var "x")
def coordinatePower : Expr := .pow (.var "x") (.var "n")
def argument : Expr := .app2 .mul (.var "c") coordinatePower
def angle (reciprocal : Bool) : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
    (if reciprocal then .pow argument (.int (-1)) else argument)))
def shiftedOrder : Expr := .app2 .add (.var "m") (.int 1)
def scaledWeight : Expr := .pow scaledVariable (.var "m")
def unscaledKernel : Expr :=
  .app2 .mul (.app2 .mul scaledWeight coordinatePower)
    (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow argument (.int 2)))) (.int (-1)))
def partsResult (reciprocal : Bool) : Expr :=
  .app2 .add
    (.app2 .mul (.app2 .mul (.pow scaledVariable shiftedOrder) (angle reciprocal))
      (.pow (.app2 .mul (.var "d") shiftedOrder) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n"))
      (.pow shiftedOrder (.int (-1)))) (.var "I1"))

private theorem angle_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    (ic : InverseFunctionDerivativeLaws I) (r : Bool) {q : 𝕜 → 𝕜} {t q' : 𝕜}
    (hq : HasDerivAt q q' t) (hz : r = true → q t ≠ 0)
    (hd : I.fnDefined .arctanh (if r then (q t)⁻¹ else q t)) :
    (1 - q t ^ 2 ≠ 0) ∧
      HasDerivAt (fun x => I.fn .arctanh (if r then (q x)⁻¹ else q x)) (q' / (1 - q t ^ 2)) t := by
  cases r
  · simp only [Bool.false_eq_true, ite_false] at hd ⊢
    exact ⟨ic.arctanh_ne _ hd, (hasDerivAt_fun_comp (f := q) (ic.hasDerivAt_arctanh _ hd) hq).congr_deriv (by ring)⟩
  · simp only [Bool.true_eq, ite_true] at hd ⊢
    have h0 := hz rfl
    have h1 := ic.arctanh_ne _ hd
    have hs : 1 - q t ^ 2 ≠ 0 := by
      intro he
      apply h1
      field_simp
      linear_combination -he
    refine ⟨hs, (hasDerivAt_fun_comp (f := fun x => (q x)⁻¹) (ic.hasDerivAt_arctanh _ hd) (hq.fun_inv h0)).congr_deriv ?_⟩
    have hs' : -1 + q t ^ 2 ≠ 0 := by
      intro h; apply hs; linear_combination -h
    field_simp [h0, h1, hs, hs']
    ring_nf
    field_simp [hs']
    ring

private theorem parts_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (r : Bool) : ReductionHoldsForAllExponents I P "x" [.ne (.var "m") (.int (-1))]
      (.app2 .mul scaledWeight (angle r)) (partsResult r) [("I1", unscaledKernel)] := by
  intro env hc t hF
  simp [scaledWeight, scaledVariable, angle, argument, coordinatePower, shiftedOrder, unscaledKernel, partsResult,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one,
    K.pow_two] at hc hF ⊢
  generalize ha : env "a" = a, hb : env "b" = b, hc' : env "c" = c, hd' : env "d" = d,
    hm : env "m" = m, hn : env "n" = n at *
  let q (x : 𝕜) := c * P.pow x n
  have hs : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m ∧ P.powDefined x n ∧
      (r = true → q x ≠ 0) ∧ I.fnDefined .arctanh (if r then (q x)⁻¹ else q x) := by
    cases r
    · have h := hF
      simp [DefinedWithPowers, evalWithPowers, hc', hn] at h
      filter_upwards [h.1, h.2.1, h.2.2] with x hx hy hz
      exact ⟨hx, hy, by simp, hz⟩
    · simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, hc', hn, q] at hF ⊢
      have c0 : c ≠ 0 := hF.2.1.2.self_of_nhds.elim (fun h => h.1)
        fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      exact ⟨hF.1, hF.2.1.1, ⟨c0, hF.2.1.1.mono fun _ h => A.ne_zero _ _ h⟩, hF.2.2⟩
  have hd : d ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hs.self_of_nhds.1)
  have ht : t ≠ 0 := K.ne_zero _ _ hs.self_of_nhds.2.1
  have hm1 : m + 1 ≠ 0 := by intro h; apply hc; linear_combination h
  have hshift : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) := hs.mono fun x h => K.defined_of_eq_add_int (1) h.1 (by push_cast; ring)
  have hq := (K.hasDerivAt_comp_div (f := fun x => x) hs.self_of_nhds.2.1 (hasDerivAt_id' t)).const_mul c
  have ⟨hden, hang⟩ := angle_derivative ic r hq hs.self_of_nhds.2.2.1 hs.self_of_nhds.2.2.2
  have hden' : ∀ᶠ x in 𝓝 t, 1 + -(q x ^ 2) ≠ 0 := by
    have hcont : ContinuousAt (fun x => 1 + -(q x ^ 2)) t :=
      continuousAt_const.add (hq.continuousAt.pow 2).neg
    exact hcont.eventually (isOpen_ne.mem_nhds (by simpa [sub_eq_add_neg] using hden))
  have hb1 := hs.mono fun _ h => h.1
  have hb2 := hs.mono fun _ h => h.2.1
  cases r <;> simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, ha, hb, hc', hd', hm, hn] at hang hs ⊢ <;>
    refine ⟨⟨⟨hb1, hb2⟩,
      ⟨hb2, hden'.mono (fun _ h => Or.inl h)⟩⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  case false.refine_1 =>
    exact ⟨⟨⟨hshift, hb2, by simpa [q] using hs.2.2⟩, Or.inl ⟨hd, hm1⟩⟩, Or.inl hm1⟩
  case true.refine_1 =>
    have hz := hs.2.2.1.self_of_nhds
    have c0 : c ≠ 0 := left_ne_zero_of_mul (show c * P.pow t n ≠ 0 from hz)
    exact ⟨⟨⟨hshift, ⟨hb2, hb2.mono fun _ h => Or.inl ⟨c0, A.ne_zero _ _ h⟩⟩,
      by simpa [q] using hs.2.2.2⟩, Or.inl ⟨hd, hm1⟩⟩, Or.inl hm1⟩
  all_goals
    have hpow := K.hasDerivAt_comp_div (f := fun x => d * x) hshift.self_of_nhds ((hasDerivAt_id' t).const_mul d)
    have hh := (((hpow.fun_mul ((hang.const_mul b).const_add a)).mul_const (d * (m + 1))⁻¹).fun_add
      (hΦ.const_mul (-1 * b * c * n * (m + 1)⁻¹)))
    simp only [mul_inv_rev, neg_mul, one_mul] at hh
    apply hh.congr_deriv
    rw [K.pow_eq_pow_mul_of_eq_add_nat (mul_ne_zero hd ht) _ _ 1 (by push_cast; ring)]
    simp only [pow_one]
    dsimp [q] at *
    field_simp [hd, ht, hm1, hden, sub_eq_add_neg]
    ring

end UnscaledParts

open UnscaledParts

/-- Integration by parts with the powers of `d x` and of `x` kept separate. -/
def rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionWithUnscaledKernel : CalculusRule :=
  { rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReduction with
    id := "integration.rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionWithUnscaledKernel"
    result := partsResult false
    integrals := [("I1", unscaledKernel)]
    conditions := [.ne (.var "m") (.int (-1))]
    description := "Integrate by parts without distributing a power across d and x" }

theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionWithUnscaledKernel_holds_real :
    rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionWithUnscaledKernel.HoldsForAllExponents .real :=
  parts_holds PowerDerivativeLaws.real PowerAlgebraLaws.real InverseFunctionDerivativeLaws.real false

theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionWithUnscaledKernel_holds_complex :
    rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionWithUnscaledKernel.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  parts_holds PowerDerivativeLaws.complex PowerAlgebraLaws.complex InverseFunctionDerivativeLaws.complex false

/-- Integration by parts with the powers of `d x` and of `x` kept separate. -/
def rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyWithUnscaledKernel : CalculusRule :=
  { rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy with
    id := "integration.rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyWithUnscaledKernel"
    result := partsResult false
    integrals := [("I1", unscaledKernel)]
    conditions := [.ne (.var "m") (.int (-1))]
    description := "Integrate by parts without distributing a power across d and x" }

theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyWithUnscaledKernel_holds_real :
    rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyWithUnscaledKernel.HoldsForAllExponents .real :=
  parts_holds PowerDerivativeLaws.real PowerAlgebraLaws.real InverseFunctionDerivativeLaws.real false

theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyWithUnscaledKernel_holds_complex :
    rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyWithUnscaledKernel.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  parts_holds PowerDerivativeLaws.complex PowerAlgebraLaws.complex InverseFunctionDerivativeLaws.complex false

/-- Integration by parts with the powers of `d x` and of `x` kept separate. -/
def rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionWithUnscaledKernel : CalculusRule :=
  { rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReduction with
    id := "integration.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionWithUnscaledKernel"
    result := partsResult true
    integrals := [("I1", unscaledKernel)]
    conditions := [.ne (.var "m") (.int (-1))]
    description := "Integrate by parts without distributing a power across d and x" }

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionWithUnscaledKernel_holds_real :
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionWithUnscaledKernel.HoldsForAllExponents .real :=
  parts_holds PowerDerivativeLaws.real PowerAlgebraLaws.real InverseFunctionDerivativeLaws.real true

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionWithUnscaledKernel_holds_complex :
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionWithUnscaledKernel.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  parts_holds PowerDerivativeLaws.complex PowerAlgebraLaws.complex InverseFunctionDerivativeLaws.complex true

/-- Integration by parts with the powers of `d x` and of `x` kept separate. -/
def rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyWithUnscaledKernel : CalculusRule :=
  { rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy with
    id := "integration.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyWithUnscaledKernel"
    result := partsResult true
    integrals := [("I1", unscaledKernel)]
    conditions := [.ne (.var "m") (.int (-1))]
    description := "Integrate by parts without distributing a power across d and x" }

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyWithUnscaledKernel_holds_real :
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyWithUnscaledKernel.HoldsForAllExponents .real :=
  parts_holds PowerDerivativeLaws.real PowerAlgebraLaws.real InverseFunctionDerivativeLaws.real true

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyWithUnscaledKernel_holds_complex :
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyWithUnscaledKernel.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  parts_holds PowerDerivativeLaws.complex PowerAlgebraLaws.complex InverseFunctionDerivativeLaws.complex true

end OSR.Rubi
