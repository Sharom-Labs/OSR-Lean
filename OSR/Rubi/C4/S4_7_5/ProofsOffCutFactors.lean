module

public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Nonconstant
public import OSR.Rubi.C4.S4_7_5.StatedOffCutFactors
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.PiecewiseLinearIntegrals
public import OSR.Toolkit.PowerWeights
public import OSR.Toolkit.ReadsDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Rubi section 4.7.5: factors of a power, off the branch cuts -/

namespace OSR.Rubi.S4_7_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

theorem rule79_offCut_v2fractional_complex : CRule.HoldsFX rule79_offCut.heads rule79_offCut .complex := by
  refine ⟨by simp [Supported, rule79_offCut.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine cutThin_of_varies fun env hc t hF e he => ?_
    have L := Laws.complexWith E
    have rv := readsDifferentiable_complex (by simp [rule79_offCut.heads]) hE
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule79_offCut] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := readsNonconstant_complex (by simp [rule79_offCut.heads]) hE
    have hn : Varies t fun v => (Interp.complex.withExt E).ext.fn "v" [v] := Varies.of_nonconstant k1
      (by simpa using (rn _).1 hc.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rule79_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, (hn.const_mul (c := env "a") hc.2.1).congr fun v => ?_⟩
      · rw [show rule79_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule79_offCut.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, hn.congr fun v => ?_⟩
      · rw [show rule79_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule79_offCut.x = "x" from rfl]
        read_powers
  change AntiderivRecHoldsF _ _ "x" rule79_offCut.conditions (cutAway rule79_offCut.body rule79_offCut.offCutComplex)
    rule79_offCut.result rule79_offCut.integrals
  refine antiderivRecHoldsF_at (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have L := Laws.complexWith E
  have rv := readsDifferentiable_complex (by simp [rule79_offCut.heads]) hE
  replace hc := L.conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
  simp only [rule79_offCut] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).ext.fn "v" [v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.read _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExt.complexWith E).powDefined (env "a" * (Interp.complex.withExt E).ext.fn "v" [v]) (env "p") → (Interp.complex.withExt E).ext.fn "v" [v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.power_weight_value (c := env "a") (p := 1) (q := env "p") (s := (env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"])) (B := (Interp.complex.withExt E).ext.fn "v" [v]) hj (by rw [L.pow.pow_one]) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.power_weight (A := fun v => env "a" * (Interp.complex.withExt E).ext.fn "v" [v]) (B := fun v => (Interp.complex.withExt E).ext.fn "v" [v]) (c := env "a") (p := 1) (r := (env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"])) (s := (env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"]))
    (k1.self_of_nhds.hasDerivAt) (.of_forall fun v => by rw [L.pow.pow_one])
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.read _ _).1, (L.read _ _).2]
  simp only [rule79_offCut]
  read_powers
  refine ⟨fun v => (PowerExt.complexWith E).pow (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "p"]) * (PowerExt.complexWith E).pow (env "a" * (Interp.complex.withExt E).ext.fn "v" [v]) ((env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"])) * ((PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) ((env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"])))⁻¹, ?_, ?_, ?_⟩
  · refine ((hw.const_mul ((PowerExt.complexWith E).pow (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "p"]))).congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, hj, L.pow.pow_int]
    ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExt.complexWith E).powDefined ((Interp.complex.withExt E).ext.fn "v" [v]) q := fun q => .inl hb
    have ha : (PowerExt.complexWith E).powDefined (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "p"]) := by rw [hj]; exact L.pow.int_defined _ j hc.2.1
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

theorem rule80_offCut_v2fractional_complex : CRule.HoldsFX rule80_offCut.heads rule80_offCut .complex := by
  refine ⟨by simp [Supported, rule80_offCut.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine cutThin_of_varies fun env hc t hF e he => ?_
    have L := Laws.complexWith E
    have rv := readsDifferentiable_complex (by simp [rule80_offCut.heads]) hE
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule80_offCut] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := readsNonconstant_complex (by simp [rule80_offCut.heads]) hE
    have hn : Varies t fun v => (Interp.complex.withExt E).ext.fn "v" [v] := Varies.of_nonconstant k1
      (by simpa using (rn _).1 hc.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rule80_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, (hn.power (E := E) (n := env "m") hc.2.1 (hF.mono fun v hv => by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1)).congr fun v => ?_⟩
      · rw [show rule80_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule80_offCut.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, hn.congr fun v => ?_⟩
      · rw [show rule80_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule80_offCut.x = "x" from rfl]
        read_powers
  change AntiderivRecHoldsF _ _ "x" rule80_offCut.conditions (cutAway rule80_offCut.body rule80_offCut.offCutComplex)
    rule80_offCut.result rule80_offCut.integrals
  refine antiderivRecHoldsF_at (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have L := Laws.complexWith E
  have rv := readsDifferentiable_complex (by simp [rule80_offCut.heads]) hE
  replace hc := L.conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
  simp only [rule80_offCut] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "v" [v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).ext.fn "v" [v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.read _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) (env "m")) (env "p") → (Interp.complex.withExt E).ext.fn "v" [v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.power_weight_value (c := 1) (p := env "m") (q := (env "m" * env "p")) (s := (env "m" * (env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"]))) (B := (Interp.complex.withExt E).ext.fn "v" [v]) hj (by rw [one_mul]) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.power_weight (A := fun v => (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) (env "m")) (B := fun v => (Interp.complex.withExt E).ext.fn "v" [v]) (c := 1) (p := env "m") (r := (env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"])) (s := (env "m" * (env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"])))
    (k1.self_of_nhds.hasDerivAt) (.of_forall fun v => by rw [one_mul])
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.read _ _).1, (L.read _ _).2]
  simp only [rule80_offCut]
  read_powers
  refine ⟨fun v => (PowerExt.complexWith E).pow ((PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) (env "m")) ((env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"])) * ((PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [v]) ((env "m" * (env "p" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "p"]))))⁻¹, ?_, ?_, ?_⟩
  · refine (hw.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, one_zpow]
    ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExt.complexWith E).powDefined ((Interp.complex.withExt E).ext.fn "v" [v]) q := fun q => .inl hb
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

theorem rule14_offCut_v2fractional_complex : CRule.HoldsFX rule14_offCut.heads rule14_offCut .complex := by
  refine ⟨by simp [Supported, rule14_offCut.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine cutThin_of_varies fun env hc t hF e he => ?_
    have L := Laws.complexWith E
    have rv := readsDifferentiable_complex (by simp [rule14_offCut.heads]) hE
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule14_offCut] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := readsNonconstant_complex (by simp [rule14_offCut.heads]) hE
    have hn : Varies t fun v => (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v] := Varies.of_nonconstant k1
      (by simpa using (rn _).1 hc.2.2.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rule14_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, ((((hn.const_mul (c := env "b") hc.2.2.1)).power (E := E) (n := env "p") hc.2.2.2.1 (hF.mono fun v hv => by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1)).const_mul (c := env "a") hc.2.1).congr fun v => ?_⟩
      · rw [show rule14_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule14_offCut.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, (hn.const_mul (c := env "b") hc.2.2.1).congr fun v => ?_⟩
      · rw [show rule14_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule14_offCut.x = "x" from rfl]
        read_powers
  change AntiderivRecHoldsF _ _ "x" rule14_offCut.conditions (cutAway rule14_offCut.body rule14_offCut.offCutComplex)
    rule14_offCut.result rule14_offCut.integrals
  refine antiderivRecHoldsF_at (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have L := Laws.complexWith E
  have rv := readsDifferentiable_complex (by simp [rule14_offCut.heads]) hE
  replace hc := L.conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
  simp only [rule14_offCut] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.read _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExt.complexWith E).powDefined (env "a" * (PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (env "n") → env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.power_weight_value (c := env "a") (p := env "p") (q := (env "n" * env "p")) (s := (env "p" * (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"]))) (B := env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) hj (rfl) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.power_weight (A := fun v => env "a" * (PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (B := fun v => env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (c := env "a") (p := env "p") (r := (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"])) (s := (env "p" * (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"])))
    (k1.self_of_nhds.hasDerivAt.const_mul _) (.of_forall fun v => rfl)
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.read _ _).1, (L.read _ _).2]
  simp only [rule14_offCut]
  read_powers
  refine ⟨fun v => (PowerExt.complexWith E).pow (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "n"]) * (PowerExt.complexWith E).pow (env "a" * (PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) ((env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"])) * ((PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) ((env "p" * (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"]))))⁻¹, ?_, ?_, ?_⟩
  · refine ((hw.const_mul ((PowerExt.complexWith E).pow (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "n"]))).congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, hj, L.pow.pow_int]
    try ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExt.complexWith E).powDefined (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) q := fun q => .inl hb
    have ha : (PowerExt.complexWith E).powDefined (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "n"]) := by rw [hj]; exact L.pow.int_defined _ j hc.2.1
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

theorem rule69_offCut_v2fractional_complex : CRule.HoldsFX rule69_offCut.heads rule69_offCut .complex := by
  refine ⟨by simp [Supported, rule69_offCut.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine cutThin_of_varies fun env hc t hF e he => ?_
    have L := Laws.complexWith E
    have rv := readsDifferentiable_complex (by simp [rule69_offCut.heads]) hE
    replace hc := L.conds hc
    replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
    simp only [rule69_offCut] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := readsNonconstant_complex (by simp [rule69_offCut.heads]) hE
    have hn : Varies t fun v => (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v] := Varies.of_nonconstant k1
      (by simpa using (rn _).1 hc.2.2.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rule69_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, ((((hn.const_mul (c := env "b") hc.2.2.1)).power (E := E) (n := env "p") hc.2.2.2.1 (hF.mono fun v hv => by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1)).const_mul (c := env "a") hc.2.1).congr fun v => ?_⟩
      · rw [show rule69_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule69_offCut.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.read _ _).2.2 ?_, (hn.const_mul (c := env "b") hc.2.2.1).congr fun v => ?_⟩
      · rw [show rule69_offCut.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.read _ _).1, show rule69_offCut.x = "x" from rfl]
        read_powers
  change AntiderivRecHoldsF _ _ "x" rule69_offCut.conditions (cutAway rule69_offCut.body rule69_offCut.offCutComplex)
    rule69_offCut.result rule69_offCut.integrals
  refine antiderivRecHoldsF_at (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have L := Laws.complexWith E
  have rv := readsDifferentiable_complex (by simp [rule69_offCut.heads]) hE
  replace hc := L.conds hc
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
  simp only [rule69_offCut] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.read _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExt.complexWith E).powDefined (env "a" * (PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (env "n") → env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.power_weight_value (c := env "a") (p := env "p") (q := (env "n" * env "p")) (s := (env "p" * (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"]))) (B := env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) hj (rfl) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.power_weight (A := fun v => env "a" * (PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (B := fun v => env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (c := env "a") (p := env "p") (r := (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"])) (s := (env "p" * (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"])))
    (k1.self_of_nhds.hasDerivAt.const_mul _) (.of_forall fun v => rfl)
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.read _ _).1, (L.read _ _).2]
  simp only [rule69_offCut]
  read_powers
  refine ⟨fun v => (PowerExt.complexWith E).pow (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "n"]) * (PowerExt.complexWith E).pow (env "a" * (PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) ((env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"])) * ((PowerExt.complexWith E).pow (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) ((env "p" * (env "n" + -1 * (Interp.complex.withExt E).ext.fn "k" [env "n"]))))⁻¹, ?_, ?_, ?_⟩
  · refine ((hw.const_mul ((PowerExt.complexWith E).pow (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "n"]))).congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, hj, L.pow.pow_int]
    ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExt.complexWith E).powDefined (env "b" * (Interp.complex.withExt E).ext.fn "F" [env "c" + env "d" * v]) q := fun q => .inl hb
    have ha : (PowerExt.complexWith E).powDefined (env "a") ((Interp.complex.withExt E).ext.fn "k" [env "n"]) := by rw [hj]; exact L.pow.int_defined _ j hc.2.1
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

end OSR.Rubi.S4_7_5
