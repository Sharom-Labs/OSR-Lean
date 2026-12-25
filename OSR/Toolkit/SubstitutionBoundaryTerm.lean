module

public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-! # A substitution with a boundary term, and powers of a square root

Some rules give `∫ F dx = B(x) + φ(x) (∫ H dy)[y = g(x)]`: an integration by parts and a substitution in one step. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A rule `∫ F dx = B(x) + φ(x) (∫ H dy)[y = g(x)]` with `y' ≠ 0` and `φ' = 0`. The proof may use that the integrand
is defined around the point. -/
theorem InterpretationLaws.substitution_holds_of_open_map_with_boundary_term (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) {n : String} {cs : List Condition} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∃ (y y' φ B B' : 𝕜 → 𝕜),
      (∀ v, exprValue I P (Function.update env "x" v) g = y v) ∧
      (∀ v z, exprValue I P (Function.update (fun k => if k = n then z else env k) "x" v) G = B v + φ v * z) ∧
      ∀ v, TermIsDefined I P (Function.update env "x" v) F → (∀ᶠ w in 𝓝 v, TermIsDefined I P (Function.update env "x" w) F) →
        HasDerivAt y (y' v) v ∧ y' v ≠ 0 ∧ HasDerivAt φ 0 v ∧ HasDerivAt B (B' v) v ∧
        TermIsDefined I P (Function.update env "x" v) g ∧ TermIsDefined I P (Function.update env "x" (y v)) H ∧
        exprValue I P (Function.update env "x" v) F =
          B' v + φ v * (exprValue I P (Function.update env "x" (y v)) H * y' v) ∧
        ∀ z, TermIsDefined I P (Function.update (fun k => if k = n then z else env k) "x" v) G) :
    SubstitutionHoldsForAllExponents I P "x" cs F G [(n, H)] [(n, g)] := by
  intro env hc t hF'
  have hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F := hF'.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  obtain ⟨y, y', φ, B, B', e, eG, h⟩ := h env (L.allConditionsHold_of_conditions hc)
  have h1 := (hF.and hF.eventually_nhds).mono fun v hv => h v hv.1 hv.2
  have h0 := h1.self_of_nhds
  have hat : ∀ v, substitutedValueAtWithPowers I P env [(n, g)] "x" n v = y v :=
    fun v => by simpa [substitutedValueAtWithPowers] using (L.evalWithPowers_eq_exprValue_and_defined_iff _ g).1.trans (e v)
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ "x" v =
      Function.update (fun k => if k = n then Φ n (y v) else env k) "x" v := by
    intro Φ v
    unfold assignmentWithSubstitutedIntegralValuesWithPowers
    congr 1
    funext k
    by_cases hk : k = n
    · subst hk
      simp [hat]
    · simp [hk]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨h1.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    refine ⟨h1.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.2.2.2.2.1
    · simp only [hat]
      have hH : ∀ᶠ w in 𝓝 (y t), TermIsDefined I P (Function.update env "x" w) H :=
        hM y _ t (h1.mono fun v hv => hv.1.differentiableAt) h0.1 h0.2.1
          (mem_map.2 (h1.mono fun v hv => hv.2.2.2.2.2.1))
      exact hH.mono fun w hw => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hw
  · simp only [List.map_cons, List.map_nil, hen]
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv.2.2.2.2.2.2.2 _)
  · have k1 := hΦ (n, H) (by simp)
    simp only [hat] at k1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ H).1] at k1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, h0.2.2.2.2.2.2.1]
    refine ((h0.2.2.2.1.fun_add (h0.2.2.1.fun_mul (k1.comp t h0.1))).congr_deriv (by ring)).congr_of_eventuallyEq
      (.of_forall fun v => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (eG v _)

/-- A power of a square root is the power of the radicand with half the exponent. A positive multiple of a base stays
off the cut. -/
structure PowersOfRoots (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  defined : ∀ u p, I.rootDefined u 2 → u ≠ 0 → P.powDefined (I.root u 2) p
  pow : ∀ u p, I.rootDefined u 2 → u ≠ 0 → P.pow (I.root u 2) (2 * p) = P.pow u p
  multiple : ∀ c u p, I.lt 0 c → P.powDefined u p → P.powDefined (c * u) p

theorem PowersOfRoots.realWithHeads (E : HeadInterpretation ℝ) : PowersOfRoots (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  defined u p h h0 := .inl (Real.sqrt_pos.2 (lt_of_le_of_ne h.2 (Ne.symm h0)))
  pow u p h _ := by
    change √u ^ (2 * p) = u ^ p
    rw [Real.rpow_mul (Real.sqrt_nonneg u), Real.rpow_two, Real.sq_sqrt h.2]
  multiple := (PowerIdentities.realWithHeads E).mul_pos

theorem PowersOfRoots.complexWithHeads (E : HeadInterpretation ℂ) :
    PowersOfRoots (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) := by
  have key : ∀ u : ℂ, u ∈ Complex.slitPlane → (Complex.log u * 2⁻¹).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro u hu
    have h1 := Complex.neg_pi_lt_arg u
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi u) (Complex.mem_slitPlane_iff_arg.1 hu).1
    have e : (Complex.log u * 2⁻¹).im = Complex.arg u / 2 := by
      rw [← Complex.log_im u]; simp [Complex.mul_im]; ring
    rw [e]
    constructor <;> linarith
  refine ⟨fun u p h h0 => ?_, fun u p h h0 => ?_, (PowerIdentities.complexWithHeads E).mul_pos⟩
  · have hu : u ∈ Complex.slitPlane := h.2.resolve_right h0
    refine .inl (.inl ?_)
    change 0 < (u ^ (2⁻¹ : ℂ)).re
    rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (key u hu))
  · have hu : u ∈ Complex.slitPlane := h.2.resolve_right h0
    change (u ^ (2⁻¹ : ℂ)) ^ (2 * p) = u ^ p
    have k := key u hu
    rw [← Complex.cpow_mul _ (by linarith [k.1, Real.pi_pos]) (by linarith [k.2, Real.pi_pos])]
    congr 1
    ring

/-- `(√u)^(2p + 1) = u^p √u`. -/
theorem PowersOfRoots.root_pow_two_mul_add_one (R : PowersOfRoots I P) (L : InterpretationLaws I P) {u p r : 𝕜} (h : I.rootDefined u 2)
    (h0 : u ≠ 0) (hr : r = 2 * p + 1) :
    P.powDefined (I.root u 2) r ∧ P.pow (I.root u 2) r = P.pow u p * I.root u 2 := by
  refine ⟨R.defined _ _ h h0, ?_⟩
  have h1 := R.defined u (2 * p) h h0
  have h2 := L.pow.pow_add_int (I.root u 2) (2 * p) 1 (L.pow.ne_zero _ _ h1)
  rw [hr, show 2 * p + 1 = 2 * p + ((1 : ℤ) : 𝕜) by push_cast; rfl, h2, zpow_one, R.pow u p h h0]

/-- `(c t)^m = c^m t^m` for an integer `m` or `c > 0`. -/
theorem PowersOfRoots.mul_pow_eq_of_int_or_pos (R : PowersOfRoots I P) (L : InterpretationLaws I P) {c t m k : 𝕜} (hm : (∃ j : ℤ, m = j) ∨ I.lt 0 c) (hc : c ≠ 0)
    (ht : P.powDefined t m) (hk : k = m + 1) :
    P.powDefined (c * t) m ∧ P.powDefined c k ∧ P.pow (c * t) m = P.pow c k * c⁻¹ * P.pow t m := by
  have h1 : P.powDefined c m := by
    rcases hm with ⟨j, rfl⟩ | h
    · exact L.pow.int_defined _ _ hc
    · exact L.root_pow _ _ (L.root_of_pos _ h).1 hc
  have t0 := L.pow.ne_zero _ _ ht
  have h2 : P.powDefined (c * t) m := by
    rcases hm with ⟨j, rfl⟩ | h
    · exact L.pow.int_defined _ _ (mul_ne_zero hc t0)
    · exact R.multiple _ _ _ h ht
  have e := L.pow.pow_add_int c m 1 hc
  refine ⟨h2, ?_, ?_⟩
  · exact L.pow.defined_of_eq_add_int 1 h1 (by rw [hk]; push_cast; rfl)
  · rw [(L.alg.mul_base c t m hm h2 ht).2, hk, show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl, e, zpow_one]
    field_simp

end OSR.Toolkit
