module

public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.C4.S4_7_8.StatedImaginaryExponent
public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.ImaginaryLogarithmFactor
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.8: powers of a sine or cosine of `a + b ln x`, with a locally constant factor -/

namespace OSR.Rubi.S4_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule9_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule9_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule9_offCut.conditions rule9_offCut.body rule9_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule9_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule9_offCut_v2fractional_complex : CRule.HoldsFX rule9_offCut.heads rule9_offCut .complex := by
  refine ⟨by simp [Supported, rule9_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule9_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule9_offCut.conditions (cutAway rule9_offCut.body rule9_offCut.offCutComplex)
    rule9_offCut.result rule9_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule9_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.sin (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient E (k := Complex.I / 2) (hasDerivAt_square_base (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.sin (d * (a + b * Complex.log v)))
      (.of_forall fun v => sin_eq_square_base _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = Complex.sin (d * (a + b * Complex.log t)) ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

theorem rule10_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule10_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule10_offCut.conditions rule10_offCut.body rule10_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule10_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule10_offCut_v2fractional_complex : CRule.HoldsFX rule10_offCut.heads rule10_offCut .complex := by
  refine ⟨by simp [Supported, rule10_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule10_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule10_offCut.conditions (cutAway rule10_offCut.body rule10_offCut.offCutComplex)
    rule10_offCut.result rule10_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule10_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.cos (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient E (k := 1 / 2) (hasDerivAt_square_base (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.cos (d * (a + b * Complex.log v)))
      (.of_forall fun v => cos_eq_square_base _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = Complex.cos (d * (a + b * Complex.log t)) ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rule21_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule21_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule21_offCut.conditions rule21_offCut.body rule21_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule21_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule21_offCut_v2fractional_complex : CRule.HoldsFX rule21_offCut.heads rule21_offCut .complex := by
  refine ⟨by simp [Supported, rule21_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule21_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule21_offCut.conditions (cutAway rule21_offCut.body rule21_offCut.offCutComplex)
    rule21_offCut.result rule21_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule21_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨hem, hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.sin (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient E (k := Complex.I / 2) (hasDerivAt_square_base (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.sin (d * (a + b * Complex.log v)))
      (.of_forall fun v => sin_eq_square_base _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = (e * t) ^ m * (Complex.sin (d * (a + b * Complex.log t)) ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

theorem rule22_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule22_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule22_offCut.conditions rule22_offCut.body rule22_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule22_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule22_offCut_v2fractional_complex : CRule.HoldsFX rule22_offCut.heads rule22_offCut .complex := by
  refine ⟨by simp [Supported, rule22_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule22_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule22_offCut.conditions (cutAway rule22_offCut.body rule22_offCut.offCutComplex)
    rule22_offCut.result rule22_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule22_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨hem, hln, hpS⟩ := hF
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => Complex.cos (d * (a + b * Complex.log v)) ^ p * v ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p)⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient E (k := 1 / 2) (hasDerivAt_square_base (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => Complex.cos (d * (a + b * Complex.log v)))
      (.of_forall fun v => cos_eq_square_base _) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p * (t ^ (Complex.I * b * d * p))⁻¹) = (e * t) ^ m * (Complex.cos (d * (a + b * Complex.log t)) ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rule39_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule39_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule39_offCut.conditions rule39_offCut.body rule39_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule39_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule39_offCut_v2fractional_complex : CRule.HoldsFX rule39_offCut.heads rule39_offCut .complex := by
  refine ⟨by simp [Supported, rule39_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule39_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule39_offCut.conditions (cutAway rule39_offCut.body rule39_offCut.offCutComplex)
    rule39_offCut.result rule39_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule39_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (Interp.complex.withExt E).fn Op1.sec u = (Complex.cos u)⁻¹ := fc.sec_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_inv E (k := 1 / 2) (hasDerivAt_square_base (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (cos_eq_square_base _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * (t ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p)⁻¹) = (Complex.cos (d * (a + b * Complex.log t)))⁻¹ ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rule40_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule40_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule40_offCut.conditions rule40_offCut.body rule40_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule40_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule40_offCut_v2fractional_complex : CRule.HoldsFX rule40_offCut.heads rule40_offCut .complex := by
  refine ⟨by simp [Supported, rule40_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule40_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule40_offCut.conditions (cutAway rule40_offCut.body rule40_offCut.offCutComplex)
    rule40_offCut.result rule40_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule40_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (Interp.complex.withExt E).fn Op1.csc u = (Complex.sin u)⁻¹ := fc.csc_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_inv E (k := Complex.I / 2) (hasDerivAt_square_base (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (sin_eq_square_base _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * (t ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p)⁻¹) = (Complex.sin (d * (a + b * Complex.log t)))⁻¹ ^ p
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

theorem rule45_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule45_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule45_offCut.conditions rule45_offCut.body rule45_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule45_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := 1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule45_offCut_v2fractional_complex : CRule.HoldsFX rule45_offCut.heads rule45_offCut .complex := by
  refine ⟨by simp [Supported, rule45_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule45_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule45_offCut.conditions (cutAway rule45_offCut.body rule45_offCut.offCutComplex)
    rule45_offCut.result rule45_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule45_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      1 + 1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨hem, ⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (Interp.complex.withExt E).fn Op1.sec u = (Complex.cos u)⁻¹ := fc.sec_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_inv E (k := 1 / 2) (hasDerivAt_square_base (1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.cos (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (cos_eq_square_base _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * t ^ (Complex.I * b * d * p) * ((1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p)⁻¹) = (e * t) ^ m * ((Complex.cos (d * (a + b * Complex.log t)))⁻¹ ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d)) ^ p = Y at *
  field_simp
  try ring

theorem rule46_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule46_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule46_offCut.conditions rule46_offCut.body rule46_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedF, evalF] using ((definedF_cutAway_complex _ _).1 hv).2
  simp [rule46_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨hs.mono fun v h => ?_, varies_square_base (ε := -1) (a := env "a") (by norm_num) hcs.1 hcs.2 hs
    fun v h => ?_⟩
  · have hx : ∀ q, (PowerExt.complexWith E).powDefined v q := fun q => .inl h
    simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd, hx]
  · rw [← exp_mul_cpow_eq_square _ _ _ h]
    simp [evalF, evalArgsF, hι]
    rfl

/-- Off the branch cuts of the new base and of the powers of `x`, over ℂ. -/
theorem rule46_offCut_v2fractional_complex : CRule.HoldsFX rule46_offCut.heads rule46_offCut .complex := by
  refine ⟨by simp [Supported, rule46_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule46_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule46_offCut.conditions (cutAway rule46_offCut.body rule46_offCut.offCutComplex)
    rule46_offCut.result rule46_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule46_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hC.2
  have ht := hs.self_of_nhds
  have hw := hC.1.2
  have hp : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => hs.mono fun _ h => .inl h
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn : ∀ᶠ v in 𝓝 t, ¬(1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p = 0 ∨
      (PowerExt.complexWith E).powDefined ((1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p) (-1) :=
    hwp.mono fun v h => .inl (A.ne_zero _ _ h)
  have hxn : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 ∨ (PowerExt.complexWith E).powDefined (v ^ q) (-1) :=
    fun q => (hp q).mono fun v h => .inl (A.ne_zero _ _ h)
  have hW : ∀ v ∈ Complex.slitPlane, 1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) =
      1 + -1 * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := fun v hv => by
    rw [← exp_mul_cpow_eq_square a b d hv]; ring
  obtain ⟨hem, ⟨hln, hfd⟩, hpS⟩ := hF
  have hfn : ∀ u, (Interp.complex.withExt E).fn Op1.csc u = (Complex.sin u)⁻¹ := fc.csc_eq
  simp only [hfn] at hpS ⊢
  refine ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, fun Φ hΦ =>
    ⟨by repeat' first | assumption | exact hp _ | exact hxn _ | refine ⟨?_, ?_⟩, ?_⟩⟩
  have hSt := hpS.self_of_nhds
  have hwt := hwp.self_of_nhds
  have hxt : t ^ (Complex.I * b * d * p) ≠ 0 := A.ne_zero _ _ (hp (Complex.I * b * d * p)).self_of_nhds
  have hwt0 : (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p ≠ 0 := A.ne_zero _ _ hwt
  have hκ : HasDerivAt (fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹ ^ p * (1 + -(Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))) ^ p * (v ^ (Complex.I * b * d * p))⁻¹) 0 t := by
    have hwt' := hwt
    change (PowerExt.complexWith E).powDefined (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) p at hwt'
    rw [hW t ht] at hwt'
    have key := hasDerivAt_exponential_quotient_inv E (k := Complex.I / 2) (hasDerivAt_square_base (-1) a b d ht)
      (hasDerivAt_imaginary_log a b d ht) (S := fun v => (Complex.sin (d * (a + b * Complex.log v)))⁻¹)
      (.of_forall fun v => congrArg _ (sin_eq_square_base _)) hSt hwt'
    refine ((key.const_mul (Complex.exp (-(p * (Complex.I * (d * a)))))⁻¹).congr_deriv (mul_zero _)).congr_of_eventuallyEq (hs.mono fun v hv => ?_)
    dsimp only
    rw [hW v hv, cpow_imaginary_eq a b d p hv]
    rw [mul_inv]
    ring
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change _ * _ + _ * ((e * t) ^ m * t ^ (Complex.I * b * d * p) * ((1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p)⁻¹) = (e * t) ^ m * ((Complex.sin (d * (a + b * Complex.log t)))⁻¹ ^ p)
  generalize t ^ (Complex.I * b * d * p) = Z at *
  generalize (1 + -(Complex.exp (2 * Complex.I * a * d) * t ^ (2 * Complex.I * b * d))) ^ p = Y at *
  field_simp
  try ring

end OSR.Rubi.S4_7_8
