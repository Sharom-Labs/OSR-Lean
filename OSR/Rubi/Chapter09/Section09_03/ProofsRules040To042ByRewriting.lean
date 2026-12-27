module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Heads.Nonconstant
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `∫ u (a v^m w^n z^q)^p dx` for unknown functions

Over ℝ the powers of the bases become powers of their absolute values, which have a value for both signs. Over ℂ
the points where a new base is on the branch cut are left out. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting` over ℝ for both signs of the bases. -/
def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting with
  id := rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.pow (.app1 .abs (.fn "z" (.args [(.var "x")]))) (.app2 .mul (.var "q") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.var "p")))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.fn "z" (.args [(.var "x")]))) (.app2 .mul (.var "p") (.var "q")))))]}

noncomputable def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm.heads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm.heads], fun E _ => by
    refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingAbsoluteValueForm, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    skip
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := hasDerivAt_abs_product_pow_factor_zero (E := E) (U := fun v => env "a" * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]) (env "n") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "z" [v]) (env "q")) (V := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (W := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v])
      (Z := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "z" [v]) (a := env "a") (m := env "m") (n := env "n") (q := env "q") (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk]) (hF.mono fun v ⟨_, ⟨⟨⟨d1, p1⟩, d2, p2⟩, d3, p3⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (InterpretationLaws.realWithHeads E), abs_one_real, mul_one, ← hk] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      obtain ⟨u1, ⟨⟨⟨d1, p1⟩, d2, p2⟩, d3, p3⟩, hu⟩ := hF.self_of_nhds
      rw [mul_comm (env "p") (env "q")]
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ (abs_pow_real p3).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ (abs_pow_real p3).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, (abs_pow_real p2).1, (abs_pow_real p3).1, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2, (abs_pow_real p2).2, (abs_pow_real p3).2]⟩

/-- `rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting` over ℂ, off the branch cuts of the bases, which are differentiable and not constant. -/
def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction : CalculusRule := {rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting with
  id := rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting.id ++ "NonconstantFunction"
  conditions := [.int (.fn "k" (.args [.var "p"])), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "z" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "z" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.fn "v" (.args [(.var "x")])), (.fn "w" (.args [(.var "x")])), (.fn "z" (.args [(.var "x")]))]}

noncomputable def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction.heads rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have rd := differentiableHeadHasItsMeaning_complex (by simp [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction.heads]) hE
  have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction.heads]) hE
  simp only [rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewritingNonconstantFunction, rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, ⟨-, dfv⟩, ⟨-, dfw⟩, ⟨-, dfz⟩, ⟨-, ncv⟩, ⟨-, ncw⟩, ⟨-, ncz⟩⟩ := hc
  have ov := hF.mono fun v hv => hv.2.1.1.1.1
  have cv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v :=
    ov.eventually_nhds.mono fun v hv => (rd _).1 dfv v hv
  have ow := hF.mono fun v hv => hv.2.1.1.2.1
  have cw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v :=
    ow.eventually_nhds.mono fun v hv => (rd _).1 dfw v hv
  have oz := hF.mono fun v hv => hv.2.1.2.1
  have cz : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "z" [v]) v :=
    oz.eventually_nhds.mono fun v hv => (rd _).1 dfz v hv
  refine ⟨⟨⟨ov, HasNonzeroDerivativeNear.of_not_eventually_const cv ((rn _).1 ncv t ov)⟩, ⟨ow, HasNonzeroDerivativeNear.of_not_eventually_const cw ((rn _).1 ncw t ow)⟩, ⟨oz, HasNonzeroDerivativeNear.of_not_eventually_const cz ((rn _).1 ncz t oz)⟩⟩, fun ⟨s1, s2, s3⟩ => ?_⟩
  obtain ⟨u1, hv, hu⟩ := hF.self_of_nhds
  have key := L.hasDerivAt_product_pow_factor_zero (U := fun v => env "a" * (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (env "m") * (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) (env "n") * (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "z" [v]) (env "q")) (V := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v])
    (W := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) (Z := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "z" [v]) (a := env "a") (m := env "m") (n := env "n") (q := env "q")
    (p := env "p") (t := t) (e := env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (.of_forall fun v => by simp only [pow_one_zero L, mul_one]) hu (.of_deriv cv.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.of_deriv cw.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s2)) (.of_deriv cz.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s3))
    (fun _ => .inl s1) (fun _ => .inl s2) (fun _ => .inl s3)
  simp only [zero_mul, pow_one_zero L, mul_one, ← L.pow.pow_int, ← hk] at key
  obtain ⟨a0, k1, k2, k3, k4⟩ := key
  have ka : (PowerExtension.complexWithHeads E).powDefined (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := hk ▸ L.pow.int_defined _ _ a0
  rw [mul_comm (env "p") (env "q")]
  refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto
      | exact .inl s1 | exact .inl s2 | exact .inl s3

/-- `rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting` over ℝ for both signs of the bases. -/
def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting with
  id := rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.var "p")))) (.pow (.app1 .abs (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.var "p")))))]}

noncomputable def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm.heads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm.heads], fun E _ => by
    refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingAbsoluteValueForm, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    skip
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := hasDerivAt_abs_product_pow_factor_zero (E := E) (U := fun v => env "a" * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (env "m") * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]) (env "n")) (V := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (W := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v])
      (Z := fun _ => 1) (a := env "a") (m := env "m") (n := env "n") (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk]) (hF.mono fun v ⟨_, ⟨⟨d1, p1⟩, d2, p2⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (InterpretationLaws.realWithHeads E), abs_one_real, mul_one, ← hk] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      obtain ⟨u1, ⟨⟨d1, p1⟩, d2, p2⟩, hu⟩ := hF.self_of_nhds
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ (abs_pow_real p2).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, (abs_pow_real p2).1, one_ne_zero, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2, (abs_pow_real p2).2]⟩

/-- `rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting` over ℂ, off the branch cuts of the bases, which are differentiable and not constant. -/
def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction : CalculusRule := {rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting with
  id := rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting.id ++ "NonconstantFunction"
  conditions := [.int (.fn "k" (.args [.var "p"])), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.fn "v" (.args [(.var "x")])), (.fn "w" (.args [(.var "x")]))]}

noncomputable def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction.heads rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have rd := differentiableHeadHasItsMeaning_complex (by simp [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction.heads]) hE
  have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction.heads]) hE
  simp only [rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewritingNonconstantFunction, rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, ⟨-, dfv⟩, ⟨-, dfw⟩, ⟨-, ncv⟩, ⟨-, ncw⟩⟩ := hc
  have ov := hF.mono fun v hv => hv.2.1.1.1
  have cv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v :=
    ov.eventually_nhds.mono fun v hv => (rd _).1 dfv v hv
  have ow := hF.mono fun v hv => hv.2.1.2.1
  have cw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v :=
    ow.eventually_nhds.mono fun v hv => (rd _).1 dfw v hv
  refine ⟨⟨⟨ov, HasNonzeroDerivativeNear.of_not_eventually_const cv ((rn _).1 ncv t ov)⟩, ⟨ow, HasNonzeroDerivativeNear.of_not_eventually_const cw ((rn _).1 ncw t ow)⟩⟩, fun ⟨s1, s2⟩ => ?_⟩
  obtain ⟨u1, hv, hu⟩ := hF.self_of_nhds
  have key := L.hasDerivAt_product_pow_factor_zero (U := fun v => env "a" * (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (env "m") * (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) (env "n")) (V := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v])
    (W := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) (Z := fun _ => 1) (a := env "a") (m := env "m") (n := env "n") (q := 0)
    (p := env "p") (t := t) (e := env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (.of_forall fun v => by simp only [pow_one_zero L, mul_one]) hu (.of_deriv cv.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.of_deriv cw.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s2)) (.const one_ne_zero t)
    (fun _ => .inl s1) (fun _ => .inl s2) (fun _ => .inl Complex.one_mem_slitPlane)
  simp only [zero_mul, pow_one_zero L, mul_one, ← L.pow.pow_int, ← hk] at key
  obtain ⟨a0, k1, k2, k3, k4⟩ := key
  have ka : (PowerExtension.complexWithHeads E).powDefined (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := hk ▸ L.pow.int_defined _ _ a0
  refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto
      | exact .inl s1 | exact .inl s2

/-- `rubi09_03Rule042FunctionTimesFunctionPowerRewriting` over ℝ for both signs of the bases. -/
def rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm : CalculusRule := {rubi09_03Rule042FunctionTimesFunctionPowerRewriting with
  id := rubi09_03Rule042FunctionTimesFunctionPowerRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.var "p")))))]}

noncomputable def rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm.heads rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm.heads], fun E _ => by
    refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
    simp only [rubi09_03Rule042FunctionTimesFunctionPowerRewritingAbsoluteValueForm, rubi09_03Rule042FunctionTimesFunctionPowerRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    skip
    obtain ⟨hp, k0, k, hk⟩ := hc
    have key := hasDerivAt_abs_product_pow_factor_zero (E := E) (U := fun v => env "a" * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (env "m")) (V := fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [v]) (W := fun _ => 1)
      (Z := fun _ => 1) (a := env "a") (m := env "m") (n := 0) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk]) (hF.mono fun v ⟨_, ⟨d1, p1⟩, hu⟩ => ?_)
    · simp only [zero_mul, pow_one_zero (InterpretationLaws.realWithHeads E), abs_one_real, mul_one, ← hk] at key
      obtain ⟨a0, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (abs_defined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => pow_defined_abs (E := E) h
      obtain ⟨u1, ⟨d1, p1⟩, hu⟩ := hF.self_of_nhds
      refine ⟨?_, ?_, k3, ?_⟩
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | tauto
      · repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real p1).1 _
          | exact pa _ a0 _
          | exact k2
          | tauto
      · linear_combination (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t] * k4
    · refine ⟨base_pos_real hp hu, (abs_pow_real p1).1, one_ne_zero, one_ne_zero, ?_⟩
      simp only [abs_mul, abs_one, Real.one_rpow, mul_one, (abs_pow_real p1).2]⟩

/-- `rubi09_03Rule042FunctionTimesFunctionPowerRewriting` over ℂ, off the branch cuts of the bases, which are differentiable and not constant. -/
def rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction : CalculusRule := {rubi09_03Rule042FunctionTimesFunctionPowerRewriting with
  id := rubi09_03Rule042FunctionTimesFunctionPowerRewriting.id ++ "NonconstantFunction"
  conditions := [.int (.fn "k" (.args [.var "p"])), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []), .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.fn "v" (.args [(.var "x")]))]}

noncomputable def rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction.heads rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have rd := differentiableHeadHasItsMeaning_complex (by simp [rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction.heads]) hE
  have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction.heads]) hE
  simp only [rubi09_03Rule042FunctionTimesFunctionPowerRewritingNonconstantFunction, rubi09_03Rule042FunctionTimesFunctionPowerRewriting] at hc hF ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  read_powers at hc hF ⊢
  obtain ⟨⟨k0, k, hk⟩, ⟨-, dfv⟩, ⟨-, ncv⟩⟩ := hc
  have ov := hF.mono fun v hv => hv.2.1.1
  have cv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v :=
    ov.eventually_nhds.mono fun v hv => (rd _).1 dfv v hv
  refine ⟨⟨ov, HasNonzeroDerivativeNear.of_not_eventually_const cv ((rn _).1 ncv t ov)⟩, fun s1 => ?_⟩
  obtain ⟨u1, hv, hu⟩ := hF.self_of_nhds
  have key := L.hasDerivAt_product_pow_factor_zero (U := fun v => env "a" * (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (env "m")) (V := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v])
    (W := fun _ => 1) (Z := fun _ => 1) (a := env "a") (m := env "m") (n := 0) (q := 0)
    (p := env "p") (t := t) (e := env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
    (.of_forall fun v => by simp only [pow_one_zero L, mul_one]) hu (.of_deriv cv.self_of_nhds.hasDerivAt (Complex.slitPlane_ne_zero s1))
    (.const one_ne_zero t) (.const one_ne_zero t)
    (fun _ => .inl s1) (fun _ => .inl Complex.one_mem_slitPlane) (fun _ => .inl Complex.one_mem_slitPlane)
  simp only [zero_mul, pow_one_zero L, mul_one, ← L.pow.pow_int, ← hk] at key
  obtain ⟨a0, k1, k2, k3, k4⟩ := key
  have ka : (PowerExtension.complexWithHeads E).powDefined (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := hk ▸ L.pow.int_defined _ _ a0
  refine ⟨?_, ?_, k3, by linear_combination (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] * k4⟩
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact k2
      | tauto
      | exact .inl s1

end

end OSR.Rubi
