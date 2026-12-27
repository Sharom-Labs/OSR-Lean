module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.CutResultSeveral
public import OSR.Toolkit.ExponentialInverseHyperbolic
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ThreeLogarithms

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: `(a + b arcsech(c x))/(d + e x)` and `(a + b arccsch(c x))/(d + e x)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section07_05_01.pow_two_eq (L : InterpretationLaws I P) (z : 𝕜) : P.pow z 2 = z ^ 2 := by simpa using L.pow.pow_int z 2

omit [CharZero 𝕜] in
theorem Section07_05_01.pow_two_defined_iff_true (_ : InterpretationLaws I P) (z : 𝕜) : ((∃ n, I.toInt? 2 = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z 2) ↔ True :=
  iff_true_intro (.inl ⟨2, by simp, by omega⟩)

/-- The arguments of the three logarithms are not 0, and they vary. -/
theorem rubi07_05_01Rule011LinearInArcsechOverLinearReduction_polylog_arguments_have_nonzero_derivative (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (C : SquareRootsOfConjugatesLaw I) (X : ExponentialOfInverseHyperbolicLaws I) {env : String → 𝕜} {t : 𝕜}
    (hc0 : env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2)
    (hF : ∀ᶠ v in 𝓝 t, (env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹) ∧ env "d" + env "e" * v ≠ 0) :
    (1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * t)⁻¹))⁻¹ ≠ 0 ∧
      1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * t)⁻¹))⁻¹ ≠ 0 ∧ 1 + 1 * (I.exp (2 * I.fn .arccosh (env "c" * t)⁻¹))⁻¹ ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹) f' t ∧ f' ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹) f' t ∧ f' ≠ 0) ∧
      ∃ f', HasDerivAt (fun v => 1 + 1 * (I.exp (2 * I.fn .arccosh (env "c" * v)⁻¹))⁻¹) f' t ∧ f' ≠ 0 := by
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨sw, w1, -⟩ := hc.exp_neg_arcsech_logarithmic_derivative_and_relations ic R C X L.fn hN
  obtain ⟨h, -, -, -⟩ := hc.hasDerivAt_arccosh_reciprocal_const_mul ic R C hN
  have l0 : (t * (I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero t0 h.prod_ne)
  have k0 := mul_ne_zero c0 d0
  have m1 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hR2 := L.root_sq _ hR
  obtain ⟨q1, q2⟩ := sub_root_ne_zero_and_add_root_ne_zero (s := (-1)) (e := env "e") (R := I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) k0 m1 (by rw [L.root_sq _ hR]; ring)
  have z1 : env "e" + env "c" * env "d" * (env "c" * t)⁻¹ ≠ 0 := by
    rw [show env "e" + env "c" * env "d" * (env "c" * t)⁻¹ = (env "d" + env "e" * t) * t⁻¹ by field_simp; ring]
    exact mul_ne_zero hy (inv_ne_zero t0)
  have f1 : ∀ v, 1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ = 1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * (I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ := fun v => by rw [mul_inv (env "c" * env "d")]; ring
  have f2 : ∀ v, 1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ = 1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * (I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ := fun v => by rw [mul_inv (env "c" * env "d")]; ring
  have f3 : ∀ v, 1 + 1 * (I.exp (2 * I.fn .arccosh (env "c" * v)⁻¹))⁻¹ = 1 + 1 * (I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ ^ 2 := fun v => by rw [X.exp_two_mul, inv_pow]
  obtain ⟨p1, p2, p3⟩ := three_logarithm_arguments_ne_zero sw.1 (one_pow 2) w1 (by rw [L.root_sq _ hR]; ring) k0 (inv_ne_zero u0) z1
  simp only [f1, f2, f3]
  refine ⟨⟨?_, ?_, p3⟩, sw.exists_hasDerivAt_one_add_const_mul_ne_zero l0 (mul_ne_zero q1 (inv_ne_zero k0)), sw.exists_hasDerivAt_one_add_const_mul_ne_zero l0 (mul_ne_zero q2 (inv_ne_zero k0)), sw.exists_hasDerivAt_one_add_const_mul_sq_ne_zero l0 one_ne_zero⟩
  · convert p1 using 1
    ring
  · convert p2 using 1
    ring

/-- At a point where the arguments of the three logarithms are off the branch cut. -/
theorem rubi07_05_01Rule011LinearInArcsechOverLinearReduction_result_and_residual_integrals_eventually_hold (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (C : SquareRootsOfConjugatesLaw I) (X : ExponentialOfInverseHyperbolicLaws I) {S : 𝕜 → Prop} (G : IsLogarithmOn I.ln S)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc0 : AllConditionsHold I P env rubi07_05_01Rule011LinearInArcsechOverLinearReduction.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi07_05_01Rule011LinearInArcsechOverLinearReduction.body)
    (hcut : ∀ e ∈ rubi07_05_01Rule011LinearInArcsechOverLinearReduction.offCutComplex, S (exprValue I P (Function.update env "x" t) e)) :
    SeveralIntegralsReductionAt I P "x" rubi07_05_01Rule011LinearInArcsechOverLinearReduction.integrals rubi07_05_01Rule011LinearInArcsechOverLinearReduction.body rubi07_05_01Rule011LinearInArcsechOverLinearReduction.result env t := by
  simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc0 hF hcut
  read_rule at hc0 hF hcut
  simp only [Section07_05_01.pow_two_defined_iff_true L, Section07_05_01.pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨c1, c2, c3⟩ := hcut
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, r3, H⟩ := G.hasDerivAt_linear_arcsech_mul_three_logarithms hc ic R C X L.fn (a := env "a") (b := env "b") hN hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have g1 := hS _ c1
  have g2 := hS _ c2
  have g3 := hS _ c3
  have E0 := X.ne (I.fn .arccosh (env "c" * t)⁻¹)
  have E2 := X.ne (2 * I.fn .arccosh (env "c" * t)⁻¹)
  have k0 : ¬env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * t)⁻¹) = 0 := mul_ne_zero (mul_ne_zero c0 d0) E0
  have r5 := inv_ne_zero r3
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "e")⁻¹ else env "b" * (env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    tauto
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.map_cons, List.map_nil]
    read_rule
    tauto
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

theorem rubi07_05_01Rule011LinearInArcsechOverLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi07_05_01Rule011LinearInArcsechOverLinearReduction.conditions rubi07_05_01Rule011LinearInArcsechOverLinearReduction.body
    rubi07_05_01Rule011LinearInArcsechOverLinearReduction.offCutComplex := by
  have key : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env rubi07_05_01Rule011LinearInArcsechOverLinearReduction.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi07_05_01Rule011LinearInArcsechOverLinearReduction.body) →
      ∀ e ∈ rubi07_05_01Rule011LinearInArcsechOverLinearReduction.offCutComplex, ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝 t,
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∧
        HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e)
          (f' v) v ∧ f' v ≠ 0 := fun env hc t hF e he => by
    classical
    have h : ∀ᶠ s in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" s) e ∧
        ∃ f', HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) f' s ∧ f' ≠ 0 := by
      refine hF.eventually_nhds.mono fun s hs => ?_
      simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.mem_cons, List.not_mem_nil, or_false] at hc hs he
      read_rule at hc hs
      simp only [Section07_05_01.pow_two_defined_iff_true (InterpretationLaws.complexWithHeads E), Section07_05_01.pow_two_eq (InterpretationLaws.complexWithHeads E), and_self, true_and] at hc
      obtain ⟨-, h1, h2, h3⟩ := rubi07_05_01Rule011LinearInArcsechOverLinearReduction_polylog_arguments_have_nonzero_derivative (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) hc hs
      have h0 := hs.self_of_nhds
      have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero (left_ne_zero_of_mul h0.1.1) hc.1
      have E0 := (ExponentialOfInverseHyperbolicLaws.complexWithHeads E).ne ((FieldInterpretation.complex.withHeadInterpretation E).fn .arccosh (env "c" * s)⁻¹)
      have E2 := (ExponentialOfInverseHyperbolicLaws.complexWithHeads E).ne (2 * (FieldInterpretation.complex.withHeadInterpretation E).fn .arccosh (env "c" * s)⁻¹)
      have k1 := mul_ne_zero k0 E0
      rcases he with rfl | rfl | rfl
      · refine ⟨?_, by read_rule; exact h1⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h2⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h3⟩
        read_rule
        tauto
    exact ⟨fun v => if hv : ∃ f', HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) f' v ∧
      f' ≠ 0 then hv.choose else 0, h.mono fun v hv => ⟨hv.1, by beta_reduce; rw [dite_eq_left hv.2]; exact hv.2.choose_spec⟩⟩
  exact branchCutsAreThin_cons_of_deriv (branchCutsAreThin_cons_of_deriv (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rubi07_05_01Rule011LinearInArcsechOverLinearReduction]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rubi07_05_01Rule011LinearInArcsechOverLinearReduction]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rubi07_05_01Rule011LinearInArcsechOverLinearReduction])

/-- Off the branch cuts of the three logarithms. -/
theorem rubi07_05_01Rule011LinearInArcsechOverLinearReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_01Rule011LinearInArcsechOverLinearReduction.heads rubi07_05_01Rule011LinearInArcsechOverLinearReduction .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by simp [rubi07_05_01Rule011LinearInArcsechOverLinearReduction]) (by simp [AllHeadsHaveMeaning, rubi07_05_01Rule011LinearInArcsechOverLinearReduction.heads]) (fun E _ => rubi07_05_01Rule011LinearInArcsechOverLinearReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => by
    have L := InterpretationLaws.complexWithHeads E
    refine L.recurrence_several_at (hF.eventually_nhds.mono fun s hs => ?_)
    exact rubi07_05_01Rule011LinearInArcsechOverLinearReduction_result_and_residual_integrals_eventually_hold L (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) (.complex_ln_slitPlane E) (fun _ hz => ln_defined_of_mem_slitPlane E hz) (L.allConditionsHold_of_conditions hc)
      (hs.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1) fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hs.self_of_nhds.2 e he).2

/-- `rubi07_05_01Rule011LinearInArcsechOverLinearReduction` over ℝ with `ln|u|` for the three logarithms. -/
def rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm : CalculusRule := {rubi07_05_01Rule011LinearInArcsechOverLinearReduction with
  id := rubi07_05_01Rule011LinearInArcsechOverLinearReduction.id ++ "RealForm"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app1 .exp (.app2 .mul (.int 2) (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "e") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app1 .exp (.app2 .mul (.int 2) (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1)))))]}

noncomputable def rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm.heads rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm.heads], fun E _ => ?_⟩
  change ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm.conditions rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm.body
    rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm.result rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm.integrals
  intro env hc0 t0 hF
  have L := InterpretationLaws.realWithHeads E
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  have hc := ArccoshDerivativeLaws.real_with_heads E
  have R : ReciprocalRoots (FieldInterpretation.real.withHeadInterpretation E) := .real E
  have C : SquareRootsOfConjugatesLaw (FieldInterpretation.real.withHeadInterpretation E) := .real E
  have X := ExponentialOfInverseHyperbolicLaws.realWithHeads E
  replace hc0 := L.allConditionsHold_of_conditions hc0
  refine L.recurrence_several_at (hF.eventually_nhds.mono fun t hF => ?_)
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm, rubi07_05_01Rule011LinearInArcsechOverLinearReduction] at hc0 hF
  read_rule at hc0 hF
  simp only [Section07_05_01.pow_two_defined_iff_true L, Section07_05_01.pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := rubi07_05_01Rule011LinearInArcsechOverLinearReduction_polylog_arguments_have_nonzero_derivative L ic hc R C X hc0 hF
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arccosh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, r3, H⟩ := (IsLogarithmOn.real_ln_abs E).hasDerivAt_linear_arcsech_mul_three_logarithms hc ic R C X L.fn (a := env "a") (b := env "b") hN hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have E0 := X.ne ((FieldInterpretation.real.withHeadInterpretation E).fn .arccosh (env "c" * t)⁻¹)
  have E2 := X.ne (2 * (FieldInterpretation.real.withHeadInterpretation E).fn .arccosh (env "c" * t)⁻¹)
  have k0 : ¬env "c" * env "d" * (FieldInterpretation.real.withHeadInterpretation E).exp ((FieldInterpretation.real.withHeadInterpretation E).fn .arccosh (env "c" * t)⁻¹) = 0 := mul_ne_zero (mul_ne_zero c0 d0) E0
  have r5 := inv_ne_zero r3
  have aD : ∀ v : ℝ, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs v := abs_defined_real E
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "e")⁻¹ else env "b" * (env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm, rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm, rubi07_05_01Rule011LinearInArcsechOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    simp only [ln_defined_abs_real]
    tauto
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm, rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.map_cons, List.map_nil]
    read_rule
    simp only [ln_defined_abs_real]
    tauto
  · simp only [rubi07_05_01Rule011LinearInArcsechOverLinearReductionRealForm, rubi07_05_01Rule011LinearInArcsechOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

/-- The arguments of the three logarithms are not 0, and they vary. -/
theorem rubi07_05_01Rule013LinearInArccschOverLinearReduction_polylog_arguments_have_nonzero_derivative (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) {env : String → 𝕜} {t : 𝕜}
    (hc0 : env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2)
    (hF : ∀ᶠ v in 𝓝 t, (env "c" * v ≠ 0 ∧ I.fnDefined .arcsinh (env "c" * v)⁻¹) ∧ env "d" + env "e" * v ≠ 0) :
    (1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * t)⁻¹) * (env "c" * env "d")⁻¹ ≠ 0 ∧
      1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * t)⁻¹) * (env "c" * env "d")⁻¹ ≠ 0 ∧ 1 + -1 * I.exp (2 * I.fn .arcsinh (env "c" * t)⁻¹) ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹) f' t ∧ f' ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹) f' t ∧ f' ≠ 0) ∧
      ∃ f', HasDerivAt (fun v => 1 + -1 * I.exp (2 * I.fn .arcsinh (env "c" * v)⁻¹)) f' t ∧ f' ≠ 0 := by
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arcsinh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨hk, -, sw, w1, -⟩ := ic.exp_arccsch_logarithmic_derivative_and_relations X L.fn u0 hf
  have l0 : -(env "c" * (t ^ 2 * I.root (1 + (env "c" * t)⁻¹ ^ 2) 2))⁻¹ ≠ 0 :=
    neg_ne_zero.2 (inv_ne_zero (mul_ne_zero c0 (mul_ne_zero (pow_ne_zero 2 t0) (L.root_ne_zero hk.1 hk.2))))
  have k0 := mul_ne_zero c0 d0
  have m1 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hR2 := L.root_sq _ hR
  obtain ⟨q1, q2⟩ := sub_root_ne_zero_and_add_root_ne_zero (s := 1) (e := env "e") (R := I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) k0 one_ne_zero (by rw [L.root_sq _ hR]; ring)
  have z1 : env "e" + env "c" * env "d" * (env "c" * t)⁻¹ ≠ 0 := by
    rw [show env "e" + env "c" * env "d" * (env "c" * t)⁻¹ = (env "d" + env "e" * t) * t⁻¹ by field_simp; ring]
    exact mul_ne_zero hy (inv_ne_zero t0)
  have f1 : ∀ v, 1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹ = 1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) := fun v => by ring
  have f2 : ∀ v, 1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹ = 1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) := fun v => by ring
  have f3 : ∀ v, 1 + -1 * I.exp (2 * I.fn .arcsinh (env "c" * v)⁻¹) = 1 + -1 * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) ^ 2 := fun v => by rw [X.exp_two_mul]
  obtain ⟨p1, p2, p3⟩ := three_logarithm_arguments_ne_zero sw.1 (by ring) w1 (by rw [L.root_sq _ hR]; ring) k0 (inv_ne_zero u0) z1
  simp only [f1, f2, f3]
  refine ⟨⟨?_, ?_, p3⟩, sw.exists_hasDerivAt_one_add_const_mul_ne_zero l0 (mul_ne_zero (mul_ne_zero m1 q1) (inv_ne_zero k0)), sw.exists_hasDerivAt_one_add_const_mul_ne_zero l0 (mul_ne_zero (mul_ne_zero m1 q2) (inv_ne_zero k0)), sw.exists_hasDerivAt_one_add_const_mul_sq_ne_zero l0 m1⟩
  · convert p1 using 1
    ring
  · convert p2 using 1
    ring

/-- At a point where the arguments of the three logarithms are off the branch cut. -/
theorem rubi07_05_01Rule013LinearInArccschOverLinearReduction_result_and_residual_integrals_eventually_hold (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) {S : 𝕜 → Prop} (G : IsLogarithmOn I.ln S)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc0 : AllConditionsHold I P env rubi07_05_01Rule013LinearInArccschOverLinearReduction.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi07_05_01Rule013LinearInArccschOverLinearReduction.body)
    (hcut : ∀ e ∈ rubi07_05_01Rule013LinearInArccschOverLinearReduction.offCutComplex, S (exprValue I P (Function.update env "x" t) e)) :
    SeveralIntegralsReductionAt I P "x" rubi07_05_01Rule013LinearInArccschOverLinearReduction.integrals rubi07_05_01Rule013LinearInArccschOverLinearReduction.body rubi07_05_01Rule013LinearInArccschOverLinearReduction.result env t := by
  simp only [rubi07_05_01Rule013LinearInArccschOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc0 hF hcut
  read_rule at hc0 hF hcut
  simp only [Section07_05_01.pow_two_defined_iff_true L, Section07_05_01.pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨c1, c2, c3⟩ := hcut
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arcsinh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, H⟩ := G.hasDerivAt_linear_arccsch_mul_three_logarithms ic X L.fn (a := env "a") (b := env "b") u0 hf hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have g1 := hS _ c1
  have g2 := hS _ c2
  have g3 := hS _ c3
  have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  have k1 : ¬env "c" * env "e" = 0 := mul_ne_zero c0 e0
  have k2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "c" * env "e")⁻¹ else env "b" * (env "c" * env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    tauto
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReduction, List.map_cons, List.map_nil]
    read_rule
    tauto
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

theorem rubi07_05_01Rule013LinearInArccschOverLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi07_05_01Rule013LinearInArccschOverLinearReduction.conditions rubi07_05_01Rule013LinearInArccschOverLinearReduction.body
    rubi07_05_01Rule013LinearInArccschOverLinearReduction.offCutComplex := by
  have key : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env rubi07_05_01Rule013LinearInArccschOverLinearReduction.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi07_05_01Rule013LinearInArccschOverLinearReduction.body) →
      ∀ e ∈ rubi07_05_01Rule013LinearInArccschOverLinearReduction.offCutComplex, ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝 t,
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∧
        HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e)
          (f' v) v ∧ f' v ≠ 0 := fun env hc t hF e he => by
    classical
    have h : ∀ᶠ s in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" s) e ∧
        ∃ f', HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) f' s ∧ f' ≠ 0 := by
      refine hF.eventually_nhds.mono fun s hs => ?_
      simp only [rubi07_05_01Rule013LinearInArccschOverLinearReduction, List.mem_cons, List.not_mem_nil, or_false] at hc hs he
      read_rule at hc hs
      simp only [Section07_05_01.pow_two_defined_iff_true (InterpretationLaws.complexWithHeads E), Section07_05_01.pow_two_eq (InterpretationLaws.complexWithHeads E), and_self, true_and] at hc
      obtain ⟨-, h1, h2, h3⟩ := rubi07_05_01Rule013LinearInArccschOverLinearReduction_polylog_arguments_have_nonzero_derivative (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) hc hs
      have h0 := hs.self_of_nhds
      have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero (left_ne_zero_of_mul h0.1.1) hc.1
      have E0 := (ExponentialOfInverseHyperbolicLaws.complexWithHeads E).ne ((FieldInterpretation.complex.withHeadInterpretation E).fn .arcsinh (env "c" * s)⁻¹)
      have E2 := (ExponentialOfInverseHyperbolicLaws.complexWithHeads E).ne (2 * (FieldInterpretation.complex.withHeadInterpretation E).fn .arcsinh (env "c" * s)⁻¹)
      have k1 := mul_ne_zero k0 E0
      rcases he with rfl | rfl | rfl
      · refine ⟨?_, by read_rule; exact h1⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h2⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h3⟩
        read_rule
        tauto
    exact ⟨fun v => if hv : ∃ f', HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) f' v ∧
      f' ≠ 0 then hv.choose else 0, h.mono fun v hv => ⟨hv.1, by beta_reduce; rw [dite_eq_left hv.2]; exact hv.2.choose_spec⟩⟩
  exact branchCutsAreThin_cons_of_deriv (branchCutsAreThin_cons_of_deriv (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rubi07_05_01Rule013LinearInArccschOverLinearReduction]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rubi07_05_01Rule013LinearInArccschOverLinearReduction]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rubi07_05_01Rule013LinearInArccschOverLinearReduction])

/-- Off the branch cuts of the three logarithms. -/
theorem rubi07_05_01Rule013LinearInArccschOverLinearReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_01Rule013LinearInArccschOverLinearReduction.heads rubi07_05_01Rule013LinearInArccschOverLinearReduction .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by simp [rubi07_05_01Rule013LinearInArccschOverLinearReduction]) (by simp [AllHeadsHaveMeaning, rubi07_05_01Rule013LinearInArccschOverLinearReduction.heads]) (fun E _ => rubi07_05_01Rule013LinearInArccschOverLinearReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => by
    have L := InterpretationLaws.complexWithHeads E
    refine L.recurrence_several_at (hF.eventually_nhds.mono fun s hs => ?_)
    exact rubi07_05_01Rule013LinearInArccschOverLinearReduction_result_and_residual_integrals_eventually_hold L (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) (.complex_ln_slitPlane E) (fun _ hz => ln_defined_of_mem_slitPlane E hz) (L.allConditionsHold_of_conditions hc)
      (hs.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1) fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hs.self_of_nhds.2 e he).2

/-- `rubi07_05_01Rule013LinearInArccschOverLinearReduction` over ℝ with `ln|u|` for the three logarithms. -/
def rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm : CalculusRule := {rubi07_05_01Rule013LinearInArccschOverLinearReduction with
  id := rubi07_05_01Rule013LinearInArccschOverLinearReduction.id ++ "RealForm"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]}

noncomputable def rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm.heads rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm.heads], fun E _ => ?_⟩
  change ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm.conditions rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm.body
    rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm.result rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm.integrals
  intro env hc0 t0 hF
  have L := InterpretationLaws.realWithHeads E
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  have X := ExponentialOfInverseHyperbolicLaws.realWithHeads E
  replace hc0 := L.allConditionsHold_of_conditions hc0
  refine L.recurrence_several_at (hF.eventually_nhds.mono fun t hF => ?_)
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm, rubi07_05_01Rule013LinearInArccschOverLinearReduction] at hc0 hF
  read_rule at hc0 hF
  simp only [Section07_05_01.pow_two_defined_iff_true L, Section07_05_01.pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := rubi07_05_01Rule013LinearInArccschOverLinearReduction_polylog_arguments_have_nonzero_derivative L ic X hc0 hF
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arcsinh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, H⟩ := (IsLogarithmOn.real_ln_abs E).hasDerivAt_linear_arccsch_mul_three_logarithms ic X L.fn (a := env "a") (b := env "b") u0 hf hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  have k1 : ¬env "c" * env "e" = 0 := mul_ne_zero c0 e0
  have k2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have aD : ∀ v : ℝ, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs v := abs_defined_real E
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "c" * env "e")⁻¹ else env "b" * (env "c" * env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm, rubi07_05_01Rule013LinearInArccschOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm, rubi07_05_01Rule013LinearInArccschOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    simp only [ln_defined_abs_real]
    tauto
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm, rubi07_05_01Rule013LinearInArccschOverLinearReduction, List.map_cons, List.map_nil]
    read_rule
    simp only [ln_defined_abs_real]
    tauto
  · simp only [rubi07_05_01Rule013LinearInArccschOverLinearReductionRealForm, rubi07_05_01Rule013LinearInArccschOverLinearReduction, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

end OSR.Rubi
