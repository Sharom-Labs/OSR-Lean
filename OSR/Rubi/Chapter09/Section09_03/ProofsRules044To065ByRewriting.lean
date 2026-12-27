module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules009To068
public import OSR.Rubi.Chapter09.Section09_03.StatedRules037To045
public import OSR.Toolkit.FactorSlope
import Mathlib.Analysis.Calculus.Deriv.Abs
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `∫ u (a + b v^n)^p dx` with `v^n` taken out of the base

Over ℝ the powers of the bases become powers of their absolute values, which have a value for both signs. Over ℂ
the points where a new base is on the branch cut are left out. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A power of a function that varies. -/
theorem Section09_03.power_hasNonzeroDerivativeNear {E : HeadInterpretation ℂ} {f : ℂ → ℂ} {t n : ℂ} (h : HasNonzeroDerivativeNear t f) (hn : n ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (f v) n) :
    HasNonzeroDerivativeNear t fun v => (PowerExtension.complexWithHeads E).pow (f v) n :=
  h.pow hn hd

/-- `a + c v^n = v^n (c + a v^(-n))` -/
theorem Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a c v n : 𝕜} (h : P.powDefined v n) :
    P.powDefined v (-1 * n) ∧ a + c * P.pow v n = P.pow v n * (c + a * P.pow v (-1 * n)) := by
  obtain ⟨h1, h2⟩ := L.pow_neg_eq_inv_pow h (e := -1 * n) (by ring)
  have := L.alg.ne_zero _ _ h
  refine ⟨h1, ?_⟩
  rw [h2]
  field_simp
  ring

/-- `b x^m + a (v0 + v1 x^vn)^(-n) ≠ 0` is constant only for `n = -1`, `m = vn`, and `b = -a v1`. -/
theorem Section09_03.not_eventually_const_monomial_add_binomial_pow {I : FieldInterpretation ℂ} {P : PowerExtension I} (L : InterpretationLaws I P) {a b m n v0 v1 vn t : ℂ} (a0 : a ≠ 0)
    (n0 : n ≠ 0) (hv1 : v1 ≠ 0) (hvn : vn ≠ 0) (hB : b * P.pow t m + a * P.pow (v0 + v1 * P.pow t vn) (-1 * n) ≠ 0)
    (c2 : m + n * vn ≠ 0 ∨ n ≠ -1 ∨ b + a * v1 ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined v m ∧ P.powDefined v vn ∧ P.powDefined (v0 + v1 * P.pow v vn) (-1 * n)) :
    ¬∀ᶠ v in 𝓝 t, b * P.pow v m + a * P.pow (v0 + v1 * P.pow v vn) (-1 * n) =
      b * P.pow t m + a * P.pow (v0 + v1 * P.pow t vn) (-1 * n) := by
  intro hc
  -- the slopes of the powers
  have sm : ∀ {v r : ℂ}, P.powDefined v r → HasLogarithmicDerivativeAt (fun v => P.pow v r) (r * v⁻¹) v := fun {v r} d => by
    simpa using (HasLogarithmicDerivativeAt.of_deriv (hasDerivAt_id' v) (L.pow.ne_zero _ _ d)).pow L d
  have sV : ∀ {v : ℂ}, P.powDefined v vn → P.powDefined (v0 + v1 * P.pow v vn) (-1 * n) →
      HasLogarithmicDerivativeAt (fun v => v0 + v1 * P.pow v vn) (v1 * (P.pow v vn * (vn * v⁻¹)) * (v0 + v1 * P.pow v vn)⁻¹) v :=
    fun d e => .of_deriv (((sm d).2.const_mul v1).const_add v0) (L.pow.ne_zero _ _ e)
  have e1 : ∀ᶠ v in 𝓝 t, b * m * P.pow v m =
      a * n * v1 * vn * (P.pow v vn * P.pow (v0 + v1 * P.pow v vn) (-1 * n) * (v0 + v1 * P.pow v vn)⁻¹) := by
    filter_upwards [h, hc.eventually_nhds] with v ⟨d1, d2, d3⟩ hv
    have k := (((sm d1).2.const_mul b).fun_add (((sV d2 d3).pow L d3).2.const_mul a)).unique
      ((hasDerivAt_const v _).congr_of_eventuallyEq hv)
    have x0 := L.pow.ne_zero _ _ d1
    have V0 := L.pow.ne_zero _ _ d3
    beta_reduce at k
    generalize P.pow (v0 + v1 * P.pow v vn) (-1 * n) = Q at *
    generalize v0 + v1 * P.pow v vn = V at *
    field_simp at k ⊢
    linear_combination k
  have bm : b * m ≠ 0 := by
    intro h0
    obtain ⟨d1, d2, d3⟩ := h.self_of_nhds
    have := e1.self_of_nhds
    rw [h0, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 n0) hv1) hvn) (mul_ne_zero (mul_ne_zero
      (L.alg.ne_zero _ _ d2) (L.alg.ne_zero _ _ d3)) (inv_ne_zero (L.pow.ne_zero _ _ d3))) this.symm
  have e2 : ∀ᶠ v in 𝓝 t, (m - vn) * v0 + v1 * (m + n * vn) * P.pow v vn = 0 := by
    filter_upwards [h, e1.eventually_nhds] with v ⟨d1, d2, d3⟩ hv
    have A := (HasLogarithmicDerivativeAt.const bm v).mul (sm d1)
    have B := (HasLogarithmicDerivativeAt.const (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 n0) hv1) hvn) v).mul
      (((sm d2).mul ((sV d2 d3).pow L d3)).mul (sV d2 d3).inv)
    have k := A.2.unique (B.congr hv).2
    have k := mul_left_cancel₀ A.1 k
    have x0 := L.pow.ne_zero _ _ d1
    have V0 := L.pow.ne_zero _ _ d3
    field_simp at k
    linear_combination k
  have s0 : HasDerivAt (fun v => P.pow v vn) (P.pow t vn * (vn * t⁻¹)) t := (sm h.self_of_nhds.2.1).2
  have e3 := ((s0.const_mul (v1 * (m + n * vn))).const_add ((m - vn) * v0)).unique
    ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq e2)
  obtain ⟨d1, d2, d3⟩ := h.self_of_nhds
  have x0 := L.pow.ne_zero _ _ d2
  have hm : m + n * vn = 0 := by
    have h5 := mul_ne_zero (L.alg.ne_zero _ _ d2) (mul_ne_zero hvn (inv_ne_zero x0))
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right h5)).resolve_left hv1
  have v00 : v0 ≠ 0 := by
    rintro rfl
    have h6 := e1.self_of_nhds
    have M0 := L.alg.ne_zero _ _ d2
    rw [zero_add] at h6 hB
    obtain rfl : m = -(n * vn) := by linear_combination hm
    have h7 : v1 * P.pow t vn ≠ 0 := mul_ne_zero hv1 M0
    have h8 : a * n * v1 * vn * (P.pow t vn * P.pow (v1 * P.pow t vn) (-1 * n) * (v1 * P.pow t vn)⁻¹) =
        a * n * vn * P.pow (v1 * P.pow t vn) (-1 * n) := by
      generalize P.pow (v1 * P.pow t vn) (-1 * n) = Q
      field_simp
    rw [h8] at h6
    exact mul_ne_zero (mul_ne_zero n0 hvn) hB (by linear_combination -h6)
  have hn : n = -1 := by
    have h6 := e2.self_of_nhds
    rw [hm, mul_zero, zero_mul, add_zero] at h6
    have h7 := (mul_eq_zero.1 h6).resolve_right v00
    have h8 : (n + 1) * vn = 0 := by linear_combination hm - h7
    linear_combination (mul_eq_zero.1 h8).resolve_right hvn
  refine ((c2.resolve_left (not_not.2 hm)).resolve_left (not_not.2 hn)) ?_
  have h9 := e1.self_of_nhds
  obtain rfl : m = vn := by linear_combination hm - vn * hn
  subst hn
  have V0 := L.pow.ne_zero _ _ d3
  have M0 := L.alg.ne_zero _ _ d2
  rw [show (-1 : ℂ) * -1 = 1 by ring, L.pow.pow_one, mul_inv_cancel_right₀ V0] at h9
  field_simp at h9
  linear_combination h9

/-- `rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting` over ℝ for both signs of the bases. -/
def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting with
  id := rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n")))))) (.var "p"))))]
  conditions := [.nint (.var "p"), .int (.fn "k" (.args [.var "p"]))]}

noncomputable def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm.heads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingAbsoluteValueForm, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    have hB : ∀ᶠ v in 𝓝 t, env "b" + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n") ≠ 0 :=
      hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ h => L.pow.ne_zero _ _ hu (by
        rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, h, mul_zero])
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := hasDerivAt_abs_product_pow_factor_zero (E := E) (U := fun v => env "a" + env "b" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (env "n"))
      (V := fun v => env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (W := fun v => env "b" + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n"))
      (Z := fun _ => 1) (a := 1) (m := env "n") (n := 1) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
      ((hF.and hB).mono fun v ⟨⟨u1, ⟨x1, p1⟩, hu⟩, hb⟩ => ?_)
    · simp only [zero_mul, one_mul, pow_one_zero L, abs_one_real, mul_one, L.pow.pow_int, one_zpow] at key
      obtain ⟨-, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      have b0 := hB.self_of_nhds
      obtain ⟨u1, ⟨x1, p1⟩, hu⟩ := hF.self_of_nhds
      have p2 := (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1
      refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
      all_goals
        repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ b0 _
          | exact k2
          | tauto
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, hb, one_ne_zero, ?_⟩
      simp only [abs_one, Real.one_rpow, Real.rpow_one, mul_one, one_mul]
      rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, abs_mul, (abs_pow_real p1).2]⟩

/-- `rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting` over ℂ, off the branch cuts of the bases, which are not constant. -/
def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction : CalculusRule := {rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting with
  id := rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting.id ++ "NonconstantFunction"
  conditions := [.int (.fn "k" (.args [.var "p"])), .ne (.var "a") (.int 0), .ne (.var "n") (.int 0), .ne (.var "v1") (.int 0), .ne (.var "vn") (.int 0)]
  offCutComplex := [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))), (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n")))))]}

noncomputable def rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction.heads : List HeadSemantics := []

theorem rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction.heads rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction.heads])
    fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewritingNonconstantFunction, rubi09_03Rule044FunctionTimesPowerOfBinomialInBinomialRewriting] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, a0, n0, v1, vn0⟩ := hc
  have dV : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) v := hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ =>
    (((L.pow.deriv v _ x1).const_mul (env "v1")).const_add (env "v0")).differentiableAt
  have dB : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => env "b" + env "a" * (PowerExtension.complexWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) (-1 * env "n")) v :=
    (hF.and dV).mono fun v ⟨⟨u1, ⟨x1, p1⟩, hu⟩, hv⟩ =>
      ((hasDerivAt_const v _).fun_add ((L.hasDerivAt_pow_comp hv.hasDerivAt (.inr (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1)).const_mul
        (env "a"))).differentiableAt
  have vV : HasNonzeroDerivativeNear t fun v => env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn") :=
    ((Section09_03.power_hasNonzeroDerivativeNear (HasNonzeroDerivativeNear.var t) vn0 (hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ => x1)).const_mul v1).const_add (env "v0")
  have np : -1 * env "n" ≠ 0 := by simpa using n0
  refine ⟨⟨⟨hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ => x1, vV⟩, hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ => ⟨x1, (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1⟩, ((Section09_03.power_hasNonzeroDerivativeNear vV np (hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ => (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1)).const_mul a0).const_add (env "b")⟩, fun ⟨s1, s2⟩ => ?_⟩
  obtain ⟨u1, ⟨x1, p1⟩, hu⟩ := hF.self_of_nhds
  have p2 := (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1
  have key := L.hasDerivAt_product_pow_factor_zero (U := fun v => env "a" + env "b" * (PowerExtension.complexWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) (env "n"))
    (V := fun v => env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn"))
    (W := fun v => env "b" + env "a" * (PowerExtension.complexWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) (-1 * env "n")) (Z := fun _ => 1) (a := 1) (m := env "n") (n := 1) (q := 0)
    (p := env "p") (t := t) (e := env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (hF.mono fun v ⟨u1, ⟨x1, p1⟩, hu⟩ => by
      simp only [pow_one_zero L, mul_one, one_mul, L.pow.pow_one]
      exact (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2) hu
    (.of_deriv dV.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.of_deriv dB.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s2)) (.const one_ne_zero t)
    (fun _ => .inl s1) (fun _ => .inl s2) (fun _ => .inl Complex.one_mem_slitPlane)
  simp only [zero_mul, one_mul, pow_one_zero L, mul_one, one_zpow] at key
  obtain ⟨-, k1, k2, k3, k4⟩ := key
  refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto

/-- `rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting` over ℝ for both signs of the bases. -/
def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting with
  id := rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n")))))) (.var "p"))))]
  conditions := [.nint (.var "p"), .int (.fn "k" (.args [.var "p"]))]}

noncomputable def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm.heads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingAbsoluteValueForm, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    have hB : ∀ᶠ v in 𝓝 t, env "b" * (PowerExtension.realWithHeads E).pow v (env "m") + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n") ≠ 0 :=
      hF.mono fun v ⟨u1, ⟨xm, x1, p1⟩, hu⟩ h => L.pow.ne_zero _ _ hu (by
        rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, h, mul_zero])
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := hasDerivAt_abs_product_pow_factor_zero (E := E) (U := fun v => env "a" + env "b" * (PowerExtension.realWithHeads E).pow v (env "m") * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (env "n"))
      (V := fun v => env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (W := fun v => env "b" * (PowerExtension.realWithHeads E).pow v (env "m") + env "a" * (PowerExtension.realWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.realWithHeads E).pow v (env "vn")) (-1 * env "n"))
      (Z := fun _ => 1) (a := 1) (m := env "n") (n := 1) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
      ((hF.and hB).mono fun v ⟨⟨u1, ⟨xm, x1, p1⟩, hu⟩, hb⟩ => ?_)
    · simp only [zero_mul, one_mul, pow_one_zero L, abs_one_real, mul_one, L.pow.pow_int, one_zpow] at key
      obtain ⟨-, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      have b0 := hB.self_of_nhds
      obtain ⟨u1, ⟨xm, x1, p1⟩, hu⟩ := hF.self_of_nhds
      have p2 := (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1
      refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
      all_goals
        repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ b0 _
          | exact k2
          | tauto
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, hb, one_ne_zero, ?_⟩
      simp only [abs_one, Real.one_rpow, Real.rpow_one, mul_one, one_mul]
      rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, abs_mul, (abs_pow_real p1).2]⟩

/-- `rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting` over ℂ, off the branch cuts of the bases, which are not constant. -/
def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction : CalculusRule := {rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting with
  id := rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting.id ++ "NonconstantFunction"
  conditions := [.int (.fn "k" (.args [.var "p"])), .ne (.var "a") (.int 0), .ne (.var "n") (.int 0), .ne (.var "v1") (.int 0), .ne (.var "vn") (.int 0), .or (.ne (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "vn"))) (.int 0)) (.or (.ne (.var "n") (.int (-1))) (.ne (.app2 .add (.var "b") (.app2 .mul (.var "a") (.var "v1"))) (.int 0)))]
  offCutComplex := [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))), (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n")))))]}

noncomputable def rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction.heads : List HeadSemantics := []

theorem rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction.heads rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction.heads])
    fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewritingNonconstantFunction, rubi09_03Rule045FunctionTimesPowerOfLinearInProductOfXAndBinomialRewriting] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, a0, n0, v1, vn0, c2⟩ := hc
  have dV : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) v := hF.mono fun v ⟨u1, ⟨xm, x1, p1⟩, hu⟩ =>
    (((L.pow.deriv v _ x1).const_mul (env "v1")).const_add (env "v0")).differentiableAt
  have dB : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => env "b" * (PowerExtension.complexWithHeads E).pow v (env "m") + env "a" * (PowerExtension.complexWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) (-1 * env "n")) v :=
    (hF.and dV).mono fun v ⟨⟨u1, ⟨xm, x1, p1⟩, hu⟩, hv⟩ =>
      ((((L.pow.deriv v _ xm)).const_mul (env "b")).fun_add ((L.hasDerivAt_pow_comp hv.hasDerivAt (.inr (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1)).const_mul
        (env "a"))).differentiableAt
  have vV : HasNonzeroDerivativeNear t fun v => env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn") :=
    ((Section09_03.power_hasNonzeroDerivativeNear (HasNonzeroDerivativeNear.var t) vn0 (hF.mono fun v ⟨u1, ⟨xm, x1, p1⟩, hu⟩ => x1)).const_mul v1).const_add (env "v0")
  have oB := hF.mono fun v ⟨u1, ⟨xm, x1, p1⟩, hu⟩ => (⟨xm, x1, (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1⟩ :
    (PowerExtension.complexWithHeads E).powDefined v (env "m") ∧ (PowerExtension.complexWithHeads E).powDefined v (env "vn") ∧
      (PowerExtension.complexWithHeads E).powDefined (env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) (-1 * env "n"))
  refine ⟨⟨⟨hF.mono fun v ⟨u1, ⟨xm, x1, p1⟩, hu⟩ => x1, vV⟩, oB, HasNonzeroDerivativeNear.of_not_eventually_const dB (Section09_03.not_eventually_const_monomial_add_binomial_pow L a0 n0 v1 vn0 (fun h => by
    obtain ⟨u1, ⟨xm, x1, p1⟩, hu⟩ := hF.self_of_nhds
    exact L.pow.ne_zero _ _ hu (by rw [(Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2, h, mul_zero])) c2 oB)⟩, fun ⟨s1, s2⟩ => ?_⟩
  obtain ⟨u1, ⟨xm, x1, p1⟩, hu⟩ := hF.self_of_nhds
  have p2 := (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L (a := 0) (c := 0) p1).1
  have key := L.hasDerivAt_product_pow_factor_zero (U := fun v => env "a" + env "b" * (PowerExtension.complexWithHeads E).pow v (env "m") * (PowerExtension.complexWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) (env "n"))
    (V := fun v => env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn"))
    (W := fun v => env "b" * (PowerExtension.complexWithHeads E).pow v (env "m") + env "a" * (PowerExtension.complexWithHeads E).pow (env "v0" + env "v1" * (PowerExtension.complexWithHeads E).pow v (env "vn")) (-1 * env "n")) (Z := fun _ => 1) (a := 1) (m := env "n") (n := 1) (q := 0)
    (p := env "p") (t := t) (e := env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (hF.mono fun v ⟨u1, ⟨xm, x1, p1⟩, hu⟩ => by
      simp only [pow_one_zero L, mul_one, one_mul, L.pow.pow_one]
      exact (Section09_03.add_mul_pow_eq_pow_mul_add_pow_neg L p1).2) hu
    (.of_deriv dV.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.of_deriv dB.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s2)) (.const one_ne_zero t)
    (fun _ => .inl s1) (fun _ => .inl s2) (fun _ => .inl Complex.one_mem_slitPlane)
  simp only [zero_mul, one_mul, pow_one_zero L, mul_one, one_zpow] at key
  obtain ⟨-, k1, k2, k3, k4⟩ := key
  refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto

/-- `|x|` has the logarithmic derivative `1/x`. -/
theorem Section09_03.hasLogarithmicDerivativeAt_abs {x : ℝ} (h : x ≠ 0) : HasLogarithmicDerivativeAt (fun v : ℝ => |v|) x⁻¹ x := by
  refine ⟨abs_ne_zero.2 h, (hasDerivAt_abs h).congr_deriv ?_⟩
  change (SignType.sign x : ℝ) = |x| * x⁻¹
  rcases lt_or_gt_of_ne h with h | h
  · rw [abs_of_neg h, sign_neg h]
    field_simp
    simp
  · rw [abs_of_pos h, sign_pos h]
    field_simp
    simp

/-- The factor `(a + b x^m)^p (-b - a x^(-m))^(-p) / X^(m p)`, where `X` is `x` or `|x|`. -/
theorem Section09_03.hasDerivAt_opposite_binomial_powers_zero {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a b c d m n p q t : 𝕜} {X : 𝕜 → 𝕜} (h1 : a + d = 0) (h2 : b + c = 0) (h3 : m + n = 0) (h4 : p + q = 0)
    (hX : HasLogarithmicDerivativeAt X t⁻¹ t) (dX : P.powDefined (X t) (m * p)) (dm : P.powDefined t m) (dn : P.powDefined t n)
    (hp : P.powDefined (a + b * P.pow t m) p) (hq : P.powDefined (c + d * P.pow t n) q) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v m) p * P.pow (c + d * P.pow v n) q * (P.pow (X v) (m * p))⁻¹) 0 t := by
  have t0 := L.pow.ne_zero _ _ dm
  have k := HasLogarithmicDerivativeAt.of_deriv (hasDerivAt_id' t) t0
  have km := (((k.pow L dm).2.const_mul b).const_add a)
  have kn := (((k.pow L dn).2.const_mul d).const_add c)
  have U0 := L.pow.ne_zero _ _ hp
  have V0 := L.pow.ne_zero _ _ hq
  refine ((((HasLogarithmicDerivativeAt.of_deriv km U0).pow L hp).mul ((HasLogarithmicDerivativeAt.of_deriv kn V0).pow L hq)).mul
    (hX.pow L dX).inv).hasDerivAt_zero ?_
  obtain rfl : d = -a := by linear_combination h1
  obtain rfl : c = -b := by linear_combination h2
  obtain rfl : q = -p := by linear_combination h4
  have e := (L.pow_neg_eq_inv_pow dm (e := n) (by linear_combination h3)).2
  obtain rfl : n = -m := by linear_combination h3
  have M0 := L.alg.ne_zero _ _ dm
  beta_reduce
  rw [e] at V0 ⊢
  generalize P.pow t m = M at *
  have W0 : a + M * b ≠ 0 := by rwa [mul_comm M]
  have e2 : -b + -a * M⁻¹ = -(a + b * M) * M⁻¹ := by
    field_simp
    ring
  rw [e2]
  field_simp
  ring

/-- `rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting` over ℝ for both signs of `x`. -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting with
  id := rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "m") (.var "p")))))]}

noncomputable def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- `rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting` over ℂ, off the branch cut of `x`. -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts : CalculusRule := {rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting with
  id := rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting.id ++ "AwayFromBranchCuts"
  offCutComplex := [(.var "x")]}

noncomputable def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm.heads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    replace hF := hF.self_of_nhds
    simp only [rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨⟨dm, hp⟩, dn, hq⟩ := hF
    have t0 := L.pow.ne_zero _ _ dm
    have dX := pow_defined_abs (E := E) t0 (env "m" * env "p")
    have X0 := L.alg.ne_zero _ _ dX
    refine ⟨⟨trivial, dX⟩, ⟨⟨⟨dm, hp⟩, dn, hq⟩, ⟨trivial, dX⟩, X0⟩,
      Section09_03.hasDerivAt_opposite_binomial_powers_zero L (X := fun v => |v|) h1 h2 h3 h4 (Section09_03.hasLogarithmicDerivativeAt_abs t0) dX dm dn hp hq, ?_⟩
    change _ * ((PowerExtension.realWithHeads E).pow |t| (env "m" * env "p"))⁻¹ *
      (_ * (PowerExtension.realWithHeads E).pow |t| (env "m" * env "p")) = _
    field_simp⟩

theorem rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads]) fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hF := hF.self_of_nhds
  simp only [rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts, rubi09_03Rule065FunctionTimesTwoBinomialPowersRewriting] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨⟨dm, hp⟩, dn, hq⟩ := hF
  refine ⟨⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩, fun s => ?_⟩
  have dX : (PowerExtension.complexWithHeads E).powDefined t (env "m" * env "p") := .inl s
  have X0 := L.alg.ne_zero _ _ dX
  refine ⟨dX, ⟨⟨⟨dm, hp⟩, dn, hq⟩, dX, X0⟩, Section09_03.hasDerivAt_opposite_binomial_powers_zero L (X := fun v => v) h1 h2 h3 h4
    ((HasLogarithmicDerivativeAt.of_deriv (hasDerivAt_id' t) (L.pow.ne_zero _ _ dm)).congr_logarithmic_derivative (one_mul _)) dX dm dn hp hq, ?_⟩
  field_simp

theorem rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts_holds_off_all_cuts

end

end OSR.Rubi
