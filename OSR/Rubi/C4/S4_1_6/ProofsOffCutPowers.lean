module

public import OSR.Rubi.C4.S4_1_6.StatedOffCutPowers
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.6: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule54_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule54_offCut.conditions rule54_offCut.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule54_offCut.conditions F' rule54_offCut.result
      rule54_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule54_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.cos (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (n) := by assumption
  have z1 : P.powDefined (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (d + e * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (d + e * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have q0 := L.fn.sq (d + e * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x) = (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
      rw [L.fn.sec_eq, L.fn.tan_eq]
      field_simp
      try ring
    have ht : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.tan_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.sec_eq, L.fn.tan_eq]
    generalize I.cos (d + e * x) = C at *
    generalize I.sin (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · generalize P.pow (I.cos (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (n) = Y1 at *
    generalize P.pow (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) = Y2 at *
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
    (varies_cosine_add_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (c := (env "c")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rule54_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule54_offCut_v2fractional_complex : CRule.HoldsFX rule54_offCut.heads rule54_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule54_offCut.heads]) rule54_offCut_cut (.inl rfl)
    fun E => rule54_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule54_offCut]))

theorem rule55_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule55_offCut.conditions rule55_offCut.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule55_offCut.conditions F' rule55_offCut.result
      rule55_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule55_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.sin (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (n) := by assumption
  have z1 : P.powDefined (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (d + e * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (d + e * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have q0 := L.fn.sq (d + e * x)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x) = (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      try ring
    have ht : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.cot_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.csc_eq, L.fn.cot_eq]
    generalize I.sin (d + e * x) = C at *
    generalize I.cos (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · generalize P.pow (I.sin (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (n) = Y1 at *
    generalize P.pow (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule55_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule55_offCut.conditions rule55_offCut.body rule55_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule55_offCut] at hc' hF
  simp only [rule55_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule55_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_add_sine (E := E) (t := t) (a := (env "c")) (b := (env "b")) (c := (env "a")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rule55_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule55_offCut_v2fractional_complex : CRule.HoldsFX rule55_offCut.heads rule55_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule55_offCut.heads]) rule55_offCut_cut (.inl rfl)
    fun E => rule55_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule55_offCut]))

theorem rule58_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule58_offCut.conditions rule58_offCut.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule58_offCut.conditions F' rule58_offCut.result
      rule58_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule58_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.fn .sec (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (m) := by assumption
  have z1 : P.powDefined (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have c0 : I.cos (d + e * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (d + e * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have gsec0 : I.fn .sec (d + e * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have q0 := L.fn.sq (d + e * x)
  have hrel : m + n = 0 := by assumption
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow (-1) 0 0 (n) h2 h2 (by push_cast; linear_combination (1) * hrel)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x) = (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos (d + e * x))⁻¹ := by
      rw [L.fn.sec_eq, L.fn.tan_eq]
      field_simp
      try ring
    have ht : 1 + I.tan (d + e * x) ^ 2 = (I.cos (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.tan_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.sec_eq, L.fn.tan_eq]
    generalize I.cos (d + e * x) = C at *
    generalize I.sin (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · rw [e0]
    generalize P.pow (I.fn .sec (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .sec (d + e * x) + c * I.tan (d + e * x)) (m) = Y1 at *
    generalize P.pow (b + a * I.cos (d + e * x) + c * I.sin (d + e * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule58_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule58_offCut.conditions rule58_offCut.body rule58_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule58_offCut] at hc' hF
  simp only [rule58_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule58_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_add_sine (E := E) (t := t) (a := (env "a")) (b := (env "b")) (c := (env "c")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rule58_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule58_offCut_v2fractional_complex : CRule.HoldsFX rule58_offCut.heads rule58_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule58_offCut.heads]) rule58_offCut_cut (.inl rfl)
    fun E => rule58_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule58_offCut]))

theorem rule59_offCut_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} (hB : Bases I P rule59_offCut.conditions rule59_offCut.body F'
      [((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule59_offCut.conditions F' rule59_offCut.result
      rule59_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule59_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have h1 : P.powDefined (I.fn .csc (d + e * x)) (n) := by assumption
  have h2 : P.powDefined (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (m) := by assumption
  have z1 : P.powDefined (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have n3 := L.pow.ne_zero _ _ z1
  have s0 : I.sin (d + e * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (d + e * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have gcsc0 : I.fn .csc (d + e * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have q0 := L.fn.sq (d + e * x)
  have hrel : m + n = 0 := by assumption
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow (-1) 0 0 (n) h2 h2 (by push_cast; linear_combination (1) * hrel)
  have u1 := L.alg.ne_zero _ _ h1
  have u2 := L.alg.ne_zero _ _ h2
  have u3 := L.alg.ne_zero _ _ z1
  have f0 := L.alg.ne_zero _ _ d0
  refine ⟨by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], by grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of], ?_, ?_⟩
  · have hw : a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x) = (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) * (I.sin (d + e * x))⁻¹ := by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      try ring
    have ht : 1 + I.fn .cot (d + e * x) ^ 2 = (I.sin (d + e * x))⁻¹ ^ 2 := by
      rw [L.fn.cot_eq]
      field_simp
      linear_combination q0
    rw [hw, ht, L.fn.csc_eq, L.fn.cot_eq]
    generalize I.sin (d + e * x) = C at *
    generalize I.cos (d + e * x) = S at *
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * C + c * S := ⟨_, rfl⟩
    have W0 : W ≠ 0 := hW ▸ n3
    rw [← hW]
    field_simp
    rw [hW]
    first
      | ring1
      | linear_combination c * q0
      | linear_combination -c * q0
      | grind
  · rw [e0]
    generalize P.pow (I.fn .csc (d + e * x)) (n) = Y0 at *
    generalize P.pow (a + b * I.fn .csc (d + e * x) + c * I.fn .cot (d + e * x)) (m) = Y1 at *
    generalize P.pow (b + a * I.sin (d + e * x) + c * I.cos (d + e * x)) (n) = Y2 at *
    try simp only [zpow_neg, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]
    field_simp
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, inv_zpow, inv_mul_cancel₀, mul_inv_cancel₀, mul_one]
    try field_simp
    try ring1
    try (rw [← mul_zpow]; congr 1; field_simp)
    try grind [L.fn.sec_eq, L.fn.csc_eq]

theorem rule59_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule59_offCut.conditions rule59_offCut.body rule59_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule59_offCut] at hc' hF
  simp only [rule59_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule59_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_add_sine (E := E) (t := t) (a := (env "c")) (b := (env "b")) (c := (env "a")) (d := (env "d")) (e := (env "e")) (by simp_all) (by simp_all)).congr fun v => by
      slope_values [rule59_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule59_offCut_v2fractional_complex : CRule.HoldsFX rule59_offCut.heads rule59_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule59_offCut.heads]) rule59_offCut_cut (.inl rfl)
    fun E => rule59_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule59_offCut]))

end OSR.Rubi.S4_1_6
