module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_1_7.StatedOffCutSums
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IntegerPowerShift
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.7: a power of a + b (c sin(e + f x) + d cos(e + f x))^2, off the branch cut -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule76_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule76_offCut.conditions rule76_offCut.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.var "a") (.int (-1))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule76_offCut.conditions F' rule76_offCut.result rule76_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule76_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨-, a0, b0, f0⟩ := hc
  have hX : a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 = a * (1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹) := by field_simp
  have X0 := L.pow.ne_zero _ _ hF
  have Y0 := L.pow.ne_zero _ _ hz
  refine ⟨⟨a0, hz⟩, ⟨⟨X0, hF⟩, ⟨a0, Y0⟩, hz⟩, ?_, inv_mul_cancel_right₀ (L.alg.ne_zero _ _ hz) _⟩
  rw [hX, mul_inv]
  ring

theorem rule76_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule76_offCut.conditions rule76_offCut.body rule76_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule76_offCut] at hc hF
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (env "b" * (env "a")⁻¹) two_pos
  have κ0 : κ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (show env "b" ≠ 0 by tauto) (inv_ne_zero (show env "a" ≠ 0 by tauto)) (by rw [← hκ]; ring)
  have hw := (varies_cosine_add_sine (E := E) (t := t) (b := 0) (d := env "e") (show env "d" ≠ 0 ∨ env "c" ≠ 0 by tauto) (show env "f" ≠ 0 by tauto)).const_mul κ0
  exact ⟨.of_forall fun v => by slope_values [rule76_offCut]; tauto,
    (Varies.one_add_sq (.of_forall fun v => by
      show DifferentiableAt ℂ (fun v => κ * (0 + env "d" * Complex.cos (env "e" + env "f" * v) + env "c" * Complex.sin (env "e" + env "f" * v))) v
      fun_prop) (hw.not_const _)).congr fun v => by
      slope_values [rule76_offCut]
      linear_combination (-1 * (env "c" * (Interp.complex.withExt E).sin (env "e" + env "f" * v) + env "d" * (Interp.complex.withExt E).cos (env "e" + env "f" * v)) ^ 2) * hκ⟩

theorem rule76_offCut_v2fractional_complex : CRule.HoldsFX rule76_offCut.heads rule76_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule76_offCut.heads]) rule76_offCut_cut (.inl rfl)
    fun E => rule76_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule76_offCut]))

end OSR.Rubi.S4_1_7
