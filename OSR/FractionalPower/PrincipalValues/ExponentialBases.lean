module

public import OSR.FractionalPower.PrincipalValues.DoubledExponents
public import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rules for exponentials with a constant base: the base may be a negative real

A rule for `F ^ (b x)` with a negative real `F` is the same rule for `√F` and `2 b`, for which the older statement speaks.
`holdsWithPrincipalValuesWithHeads_of_doubled_exponents` needs weight `0` for the integrand and the result
(`CalculusRule.canDoubleExponents`), which `decide` proves.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `Expr.weightOfDoubling` for the terms of a condition: the condition stays true. -/
def _root_.OSR.Condition.survivesDoubling (Fs ds : List String) : Condition → Bool
  | .ne a b => decide ((a.isVariableOf Fs = true ∧ (b = .int 1 ∨ b = .int 0)) ∨ (b = .int 0 ∧ (a.weightOfDoubling Fs ds []).isSome = true) ∨
      (a.weightOfDoubling Fs ds [] = some 0 ∧ b.weightOfDoubling Fs ds [] = some 0))
  | .eq a b => decide ((b = .int 0 ∧ (a.weightOfDoubling Fs ds []).isSome = true) ∨
      ((a.weightOfDoubling Fs ds []).isSome = true ∧ a.weightOfDoubling Fs ds [] = b.weightOfDoubling Fs ds []))
  | .gt a b => decide ((a.isVariableOf Fs = true ∧ b = .int 0) ∨ (a.weightOfDoubling Fs ds [] = some 0 ∧ b.weightOfDoubling Fs ds [] = some 0))
  | .ge a b => decide (a.weightOfDoubling Fs ds [] = some 0 ∧ b.weightOfDoubling Fs ds [] = some 0)
  | .defined a => (a.weightOfDoubling Fs ds []).isSome
  | .int a | .nint a | .rat a | .nrat a => decide (a.weightOfDoubling Fs ds [] = some 0)
  | .or c d => c.survivesDoubling Fs ds && d.survivesDoubling Fs ds
  | .pred _ x b a => decide (x ∉ Fs ∧ x ∉ ds) && decide (a.weightOfDoubling Fs ds [] = some 0) &&
      b.elements.all fun e => decide (e.weightOfDoubling Fs ds [x] = some 0)

theorem doubledExponents_update {Fs ds : List String} {x : String} (h : x ∉ Fs ∧ x ∉ ds) (σ : String → ℂ) (v : ℂ) :
    doubledExponents Fs ds (Function.update σ x v) = Function.update (doubledExponents Fs ds σ) x v := by
  funext n
  by_cases e : n = x
  · subst e; simp [doubledExponents, h.1, h.2]
  · simp [doubledExponents, Function.update_of_ne e]

theorem conditionHoldsWithPowers_of_doubledExponents (E : HeadInterpretation ℂ) {Fs ds : List String} {σ : String → ℂ} :
    ∀ c : Condition, c.survivesDoubling Fs ds = true →
      ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex σ c →
        ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) (doubledExponents Fs ds σ) c
  | .or c d => fun hc h => by
    simp only [Condition.survivesDoubling, Bool.and_eq_true] at hc
    exact h.imp (conditionHoldsWithPowers_of_doubledExponents E c hc.1) (conditionHoldsWithPowers_of_doubledExponents E d hc.2)
  | .pred _ x b a => fun hc h => by
    simp only [Condition.survivesDoubling, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨hx, ha⟩, hb⟩ := hc
    obtain ⟨-, e1, -, d1⟩ := value_and_domain_of_doubledExponents E (varying := []) (by simp) σ a 0 ha
    obtain ⟨c1, c2⟩ := evalBodiesOffCuts_eq (V := .complex) (env := σ) (env' := doubledExponents Fs ds σ) (x := x) (b := b)
      (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) fun e he v => by
        obtain ⟨e2, -, d2, -⟩ := value_and_domain_of_doubledExponents E (varying := [x])
          (fun F hF h => hx.1 (List.mem_singleton.1 h ▸ hF)) (Function.update σ x v) e 0 (hb e he)
        rw [zpow_zero, one_mul] at e2
        rw [doubledExponents_update hx] at e2 d2
        exact ⟨e2.symm, d2⟩
    simp only [ConditionHoldsWithPrincipalValues, c1, c2, ← e1 rfl, d1] at h
    exact h
  | .defined a => fun hc => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc
    exact (value_and_domain_of_doubledExponents E (by simp) σ a w hw).2.2.1.1
  | .gt a b => fun hc => by
    rcases of_decide_eq_true hc with ⟨ha, rfl⟩ | ⟨h1, h2⟩
    · obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      rintro ⟨-, -, h⟩
      refine ⟨trivial, trivial, ?_⟩
      simp only [evalWithPowers, doubledExponents, hm, ↓reduceIte] at h ⊢
      exact sqrt_pos_of_pos h
    · obtain ⟨e1, -, d1, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ a 0 h1
      obtain ⟨e2, -, d2, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ b 0 h2
      rw [zpow_zero, one_mul] at e1 e2
      simp only [ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, e1, e2, d1, d2]
      exact id
  | .ge a b => fun hc => by
    obtain ⟨h1, h2⟩ := of_decide_eq_true hc
    obtain ⟨e1, -, d1, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ a 0 h1
    obtain ⟨e2, -, d2, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ b 0 h2
    rw [zpow_zero, one_mul] at e1 e2
    simp only [ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, e1, e2, d1, d2]
    exact id
  | .int a | .nint a | .rat a | .nrat a => fun hc => by
    obtain ⟨e1, -, d1, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ a 0 (of_decide_eq_true hc)
    rw [zpow_zero, one_mul] at e1
    simp only [ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, e1, d1]
    exact id
  | .eq a b => fun hc h => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases of_decide_eq_true hc with ⟨rfl, hw⟩ | ⟨hw, hw'⟩ <;> obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw <;>
      obtain ⟨e1, -, d1, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ a w hw
    · refine ⟨d1.1 h1, trivial, ?_⟩
      rw [e1, h3]; simp [evalWithPowers]
    · obtain ⟨e2, -, d2, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ b w (hw' ▸ hw)
      exact ⟨d1.1 h1, d2.1 h2, by rw [e1, e2, h3]⟩
  | .ne a b => fun hc h => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases of_decide_eq_true hc with ⟨ha, rfl | rfl⟩ | ⟨rfl, hw⟩ | ⟨h4, h5⟩
    · obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      refine ⟨trivial, trivial, fun h => h3 ?_⟩
      simp only [evalWithPowers, doubledExponents, hm, ↓reduceIte] at h ⊢
      have := congrArg (· ^ 2) h
      simp only [ComplexFunctions.sqrt, Int.cast_one, one_pow] at this ⊢
      rwa [show (2 : ℂ)⁻¹ = (OfNat.ofNat 2 : ℂ)⁻¹ from rfl, Complex.cpow_ofNat_inv_pow] at this
    · obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      refine ⟨trivial, trivial, ?_⟩
      simp only [evalWithPowers, doubledExponents, hm, ↓reduceIte, Int.cast_zero, ne_eq] at h3 ⊢
      exact sqrt_ne_zero h3
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
      obtain ⟨e1, -, d1, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ a w hw
      refine ⟨d1.1 h1, trivial, ?_⟩
      rw [e1]
      simp only [evalWithPowers, Int.cast_zero] at h3 ⊢
      exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) h3
    · obtain ⟨e1, -, d1, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ a 0 h4
      obtain ⟨e2, -, d2, -⟩ := value_and_domain_of_doubledExponents E (by simp) σ b 0 h5
      rw [zpow_zero, one_mul] at e1 e2
      exact ⟨d1.1 h1, d2.1 h2, by rwa [e1, e2]⟩

section Transfer

variable {Fs ds : List String}

/-- The statement for the doubled parameters gives the statement for the given ones. -/
theorem holdsOnDomain_of_doubledExponents {r : CalculusRule} {I : FieldInterpretation ℂ} {P : PowerExtension I} {G : Expr}
    {D D' : (String → ℂ) → Expr → Prop} {C C' : (String → ℂ) → Condition → Prop}
    (hv : ∀ n ∈ r.varyingVariables, n ∉ Fs ∧ n ∉ ds) (hh : ∀ i ∈ r.integrals, i.1 ∈ r.varyingVariables) (hlimit : r.shape ≠ .limit)
    (hC : ∀ c ∈ r.conditions, ∀ σ, C' σ c → C (doubledExponents Fs ds σ) c)
    (hG : ∀ σ, (D' σ G ↔ D (doubledExponents Fs ds σ) G) ∧ evalWithPowers I P (doubledExponents Fs ds σ) G = evalWithPowers I P σ G)
    (he : ∀ e ∈ r.claimedExpressions, ∀ σ, (D' σ e ↔ D (doubledExponents Fs ds σ) e) ∧
      evalWithPowers I P (doubledExponents Fs ds σ) e = evalWithPowers I P σ e)
    (h : r.HoldsOnDomain I P D C G) : r.HoldsOnDomain I P D' C' G := by
  have hx := doubledExponents_update (hv r.x List.mem_cons_self)
  have holes : ∀ n ∈ r.integrals.map (·.1), n ∉ Fs ∧ n ∉ ds := fun n hn => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact hv _ (hh i hi)
  have hΦ : ∀ (σ : String → ℂ) (f : String → ℂ), (fun n => if n ∈ r.integrals.map (·.1) then f n else doubledExponents Fs ds σ n) =
      doubledExponents Fs ds (fun n => if n ∈ r.integrals.map (·.1) then f n else σ n) := fun σ f => by
    funext n
    by_cases hn : n ∈ r.integrals.map (·.1)
    · rw [ite_eq_left hn, doubledExponents_of_not_mem (holes n hn), ite_eq_left hn]
    · simp only [doubledExponents, hn, ite_false]
  have hR := he _ List.mem_cons_self
  have hI : ∀ i ∈ r.integrals, _ := fun i hi => he i.2 (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
  have hS : ∀ {k g}, r.substs.lookup k = some g → _ := fun {k g} hl =>
    he g (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_of_lookup_eq_some hl)))
  have hsub : ∀ (σ : String → ℂ) k v, substitutedValueAtWithPowers I P (doubledExponents Fs ds σ) r.substs r.x k v =
      substitutedValueAtWithPowers I P σ r.substs r.x k v := fun σ k v => by
    unfold substitutedValueAtWithPowers
    split
    · rw [← hx, (hS ‹_› _).2]
    · rfl
  unfold CalculusRule.HoldsOnDomain at h ⊢
  cases hs : r.shape <;> simp only [hs] at h ⊢
  case limit => exact absurd hs hlimit
  all_goals
    intro env hc t ht
    have h := h (doubledExponents Fs ds env) (fun c hm => hC c hm _ (hc c hm)) t
    simp only [assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValuesWithPowers, hsub, hΦ, ← hx, (hG _).2, (hR _).2,
      ← (hG _).1, ← (hR _).1] at h ⊢
    have h := h ht
  · exact h
  · exact h
  · refine ⟨fun i hi => (h.1 i hi).mono fun _ => (hI i hi _).1.2, fun Φ hΦ => h.2 Φ fun i hi => ?_⟩
    rw [(hI i hi _).2]; exact hΦ i hi
  · refine ⟨fun i hi => ⟨(h.1 i hi).1.mono fun _ h g hg => (hS hg _).1.2 (h g hg), (h.1 i hi).2.mono fun _ => (hI i hi _).1.2⟩,
      fun Φ hΦ => h.2 Φ fun i hi => ?_⟩
    rw [(hI i hi _).2]; exact hΦ i hi
  · intro Φ hΦ
    obtain ⟨h1, h2⟩ := h Φ fun i hi => by rw [(hI i hi _).2]; exact hΦ i hi
    exact ⟨fun i hi => (h1 i hi).mono fun _ => (hI i hi _).1.2, h2⟩

/-- What `holdsWithPrincipalValuesWithHeads_of_doubled_exponents` needs of a rule; `decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.canDoubleExponents (r : CalculusRule) (Fs ds : List String) : Bool :=
  decide (r.shape ≠ .limit) && r.varyingVariables.all (fun n => decide (n ∉ Fs ∧ n ∉ ds)) &&
  r.integrals.all (fun i => decide (i.1 ∈ r.varyingVariables)) && r.conditions.all (·.survivesDoubling Fs ds) &&
  (r.body :: undefinedOnBranchCutsOf r.body r.offCutComplex ::
    undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded :: (r.claimedExpressions ++ r.excluded)).all fun e =>
    decide (e.weightOfDoubling Fs ds r.varyingVariables = some 0)

/-- **Exponentials with a constant base.**  If `√F` for `F` and twice the parameters `ds` change neither the integrand
nor the result, then the older statement gives the one with principal values: `F` may be a negative real. -/
theorem holdsWithPrincipalValuesWithHeads_of_doubled_exponents {r : CalculusRule} {hs : List HeadSemantics} (Fs ds : List String)
    (hb : r.canDoubleExponents Fs ds = true) (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    r.HoldsWithPrincipalValuesWithHeads hs .complex := by
  simp only [CalculusRule.canDoubleExponents, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_cons,
    List.forall_mem_append] at hb
  obtain ⟨⟨⟨⟨hlimit, hv⟩, hh⟩, hC⟩, hbody, hcut, hzero, hclaimed, hexcluded⟩ := hb
  refine ⟨h.1, fun E hE => ?_⟩
  have hFv : ∀ F ∈ Fs, F ∉ r.varyingVariables := fun F hF h => (hv F h).1 hF
  have R := fun (e : Expr) (he : e.weightOfDoubling Fs ds r.varyingVariables = some 0) (σ : String → ℂ) => by
    have := value_and_domain_of_doubledExponents E hFv σ e 0 he
    rw [zpow_zero, one_mul] at this
    exact And.intro this.2.2.1 this.1
  have hx := doubledExponents_update (hv r.x List.mem_cons_self)
  have hC' := fun c hc σ => conditionHoldsWithPowers_of_doubledExponents E (σ := σ) c (hC c hc)
  obtain ⟨h1, h2, h3⟩ := holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)
  refine ⟨fun hne env hc t ht => ?_, fun env hc t ht e he => ?_,
    holdsOnDomain_of_doubledExponents hv hh hlimit hC' (R _ hzero) (fun e he => R e (hclaimed e he)) h3⟩
  · have := h1 hne (doubledExponents Fs ds env) (fun c hm => hC' c hm env (hc c hm)) t
    simp only [← hx, ← (R _ hbody _).1, ← (R _ hcut _).1] at this
    exact this ht
  · have := h2 (doubledExponents Fs ds env) (fun c hm => hC' c hm env (hc c hm)) t
    simp only [← hx, ← (R _ hcut _).1] at this
    have := this ht e he
    simpa only [← (R _ (hexcluded e he) _).1, (R _ (hexcluded e he) _).2] using this

/-- `holdsWithPrincipalValuesWithHeads_of_doubled_exponents` for a statement without heads. -/
theorem holdsWithPrincipalValues_of_doubled_exponents {r : CalculusRule} (Fs ds : List String)
    (hb : r.canDoubleExponents Fs ds = true) (h : r.HoldsForAllExponents .complex) : r.HoldsWithPrincipalValues .complex := by
  simp only [CalculusRule.canDoubleExponents, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_cons,
    List.forall_mem_append] at hb
  obtain ⟨⟨⟨⟨hlimit, hv⟩, hh⟩, hC⟩, hbody, -, -, hclaimed, -⟩ := hb
  have hFv : ∀ F ∈ Fs, F ∉ r.varyingVariables := fun F hF h => (hv F h).1 hF
  have R := fun (e : Expr) (he : e.weightOfDoubling Fs ds r.varyingVariables = some 0) (σ : String → ℂ) => by
    have := value_and_domain_of_doubledExponents FieldInterpretation.complex.ext hFv σ e 0 he
    rw [zpow_zero, one_mul] at this
    exact And.intro this.2.2.1 this.1
  exact holdsOnDomain_of_doubledExponents hv hh hlimit
    (fun c hc σ => conditionHoldsWithPowers_of_doubledExponents FieldInterpretation.complex.ext (σ := σ) c (hC c hc))
    (R _ hbody) (fun e he => R e (hclaimed e he)) (holdsForIntegrandWithPowers_iff.1 h)

end Transfer

end OSR.FractionalPower
