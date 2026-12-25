module

public import OSR.Rubi.C4.S4_1_2_1.StatedOffCutPowers
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.2.1: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule53_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule53_offCut.conditions rule53_offCut.body F'
      [((.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule53_offCut.conditions F' rule53_offCut.result
      rule53_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule53_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [n] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (b * I.sin (e + f * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-j) (n + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) (n + -1 * ↑j) h2 h2 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (d * b⁻¹) (↑j) := by
    have := L.pow.int_defined (d * b⁻¹) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (d * b⁻¹) (↑j) = (d * b⁻¹) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (a + b * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (d * I.sin (e + f * x)) (n) = Y1 at *
    generalize P.pow (b * I.sin (e + f * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule53_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule53_offCut.conditions rule53_offCut.body rule53_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule53_offCut] at hc' hF
  simp only [rule53_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule53_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
      slope_values [rule53_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule53_offCut_v2fractional_complex : CRule.HoldsFX rule53_offCut.heads rule53_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule53_offCut.heads]) rule53_offCut_cut (.inl rfl)
    fun E => rule53_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule53_offCut]))

theorem rule54_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule54_offCut.conditions rule54_offCut.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule54_offCut.conditions F' rule54_offCut.result
      rule54_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule54_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [m] = K at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have z1 : P.powDefined (1 + b * a⁻¹ * I.sin (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h])
  have q0 := L.fn.sq (e + f * x)
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * ↑j) z1 z1 (by push_cast; ring)
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) (m + -1 * ↑j) h1 h1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have i0 : P.powDefined (a) (↑j) := by
    have := L.pow.int_defined (a) (j) (by first | assumption | grind)
    push_cast at this
    exact this
  have k0 : P.pow (a) (↑j) = (a) ^ ((j : ℤ)) := by
    rw [← L.pow.pow_int]
  have f0 := L.alg.ne_zero _ _ d0
  have f1 := L.alg.ne_zero _ _ d1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    field_simp
    first
      | ring1
      | grind
  · rw [e0, e1]
    try simp only [k0, L.pow.pow_int]
    generalize P.pow (a + b * I.sin (e + f * x)) (m) = Y0 at *
    generalize P.pow (d * I.sin (e + f * x)) (n) = Y1 at *
    generalize P.pow (1 + b * a⁻¹ * I.sin (e + f * x)) (m) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule54_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule54_offCut.conditions rule54_offCut.body rule54_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule54_offCut] at hc' hF
  simp only [rule54_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule54_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b") * (env "a")⁻¹) (by grind)).const_add (1)).congr fun v => by
      slope_values [rule54_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule54_offCut_v2fractional_complex : CRule.HoldsFX rule54_offCut.heads rule54_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule54_offCut.heads]) rule54_offCut_cut (.inl rfl)
    fun E => rule54_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule54_offCut]))

end OSR.Rubi.S4_1_2_1
