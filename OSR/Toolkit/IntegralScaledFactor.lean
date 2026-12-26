module

public import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-! # A power of an integral order can be moved between scaled bases

No continuity of the untouched integrand factors is needed: the coefficient
of the residual integral is constant on the whole natural domain.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A nonzero rescaling of a defined power with an integral order has the same
order on both bases. Its integer shifts obey ordinary `zpow` multiplication. -/
theorem InterpretationLaws.integral_scaled_power (L : InterpretationLaws I P) {u c v : 𝕜} {m : ℤ}
    (hu : u = c * v) (hd : P.powDefined u (m : 𝕜)) :
    v ≠ 0 ∧ P.powDefined v (m : 𝕜) ∧
      ∀ j : ℤ, P.pow (u) ((m + j : ℤ) : 𝕜) = c ^ (m + j) * P.pow v ((m + j : ℤ) : 𝕜) := by
  have h0 := (L.pow_int_defined_iff_ne_zero m).1 hd
  rw [hu] at h0
  have hv := (mul_ne_zero_iff.1 h0).2
  refine ⟨hv, L.pow.int_defined _ _ hv, fun j => ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, hu, mul_zpow]

/-- Transfer an integral order between scaled bases, leaving the other factors
untouched. The coefficient is certified by its value at each defined point;
there is no cut, no derivative obligation on the other factors, and no
continuity requirement on any supplied function. -/
theorem InterpretationLaws.reduction_holds_of_integral_scaled_factor
    (L : InterpretationLaws I P) {cs : List Condition} {F C H : Expr} {n : String}
    (u u' v v' c m : Expr) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true)
    (hi : hasCondition cs (.int m) = true)
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (hr : PowerOfProductSplits I P cs u u' v v' c)
    (hC : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ j : ℤ,
      exprValue I P env m = j → TermIsDefined I P env c → exprValue I P env c ≠ 0 → ∀ t : 𝕜,
      let ρ := Function.update env "x" t
      TermIsDefined I P ρ u' → TermIsDefined I P ρ v → exprValue I P ρ v ≠ 0 →
      exprValue I P ρ u' = exprValue I P env c * exprValue I P ρ v →
      TermIsDefined I P ρ C ∧ exprValue I P ρ C = (exprValue I P env c) ^ j) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨⟨⟨⟨hs, hF⟩, hm⟩, mx⟩, cx⟩, hH⟩, hc⟩ := hs
  refine L.reductionHolds_of_locally_constant_factor_and_quotients [.pow u m] [.pow v' m] _ _
    (perm_cons_factorsWithoutExpression (mem_of_expressionIsMember hF)) (perm_of_samePerm hH) hn
    (fun _ hd => ⟨hd, rfl⟩) (fun _ hc t => L.have_same_values_map_substitute_variables hc t hs _) ?_
  intro env hcs t hnear
  obtain ⟨hcD, hc0, -⟩ := checkNonzeroConstantWithPower.ne_zero_and_int_or_lnDefined hc L hcs
  obtain ⟨hdm, j, hj⟩ := hcs.conditionHolds_of_contains_condition hi
  have hpoint : ∀ y : 𝕜, TermIsDefined I P (Function.update env "x" y) F →
      TermIsDefined I P (Function.update env "x" y) (.pow v' m) ∧
      TermIsDefined I P (Function.update env "x" y) C ∧
      exprValue I P (Function.update env "x" y) C = exprValue I P env c ^ j ∧
      exprValue I P (Function.update env "x" y) (.pow u m) =
        exprValue I P env c ^ j * exprValue I P (Function.update env "x" y) (.pow v' m) := by
    intro y hy
    have hu := (termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).1.1
      ((factorsOfProductAndQuotient_prod_and_defined _ _).2.1 hy _ (mem_of_expressionIsMember hF))
    obtain ⟨⟨hu', hv, hv'⟩, eu', ev', eu⟩ := hr env hcs hcD hc0 y hu.1
    have em := (L.exprValue_update_of_not_occurs y mx).1.trans hj
    rw [em] at hu
    obtain ⟨hv0, hvp, eq⟩ := L.integral_scaled_power eu hu.2.2
    obtain ⟨hd, he⟩ := hC env hcs j hj hcD hc0 y hu' hv hv0 (eu'.trans eu)
    refine ⟨(termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).1.2 ⟨hv', hu.2.1, ?_⟩,
      hd, he, ?_⟩
    · rwa [em, ev']
    · rw [(termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).2,
        (termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).2, em, ev']
      simpa using eq 0
  obtain ⟨hv, hd, he, eq⟩ := hpoint t hnear.self_of_nhds
  refine ⟨by simpa using hv, hd, (hasDerivAt_const t _).congr_of_eventuallyEq
    (hnear.mono fun v hv => (hpoint v hv).2.2.1), ?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, he, eq]

/-- Usual split factor `c^k * u^(m-k) / v^(m-k)` at integral order. -/
theorem InterpretationLaws.rewriting_holds_of_integral_split_powers
    (L : InterpretationLaws I P) {cs : List Condition} {F C H : Expr} {n : String}
    (u u' v v' c m : Expr) (k : String) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true)
    (hi : hasCondition cs (.int m) = true)
    (hk : hasCondition cs (.int (.fn k (.cons m .nil))) = true)
    (hC : checkFactorsOfConstant C n [.pow c (.fn k (.cons m .nil)), .pow u' (fracPart k m),
      .pow (.pow v (fracPart k m)) (.int (-1))] = true)
    (hr : PowerOfProductSplits I P cs u u' v v' c) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  obtain ⟨hn, hc⟩ := checkFactorsOfConstant.exprValue_eq_prod_and_defined_iff (I := I) (P := P) hC
  refine L.reduction_holds_of_integral_scaled_factor u u' v v' c m ts hs hi hn hr ?_
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  intro env hcs j hj hcD hc0 t
  dsimp only
  intro hu hv hv0 huv
  obtain ⟨z, hz⟩ := L.fracPart_spec (hcs.conditionHolds_of_contains_condition hk) hs.1.1.1.2
  obtain ⟨g1, g2, g3, g4⟩ := hz t
  have cc := L.exprValue_update_of_not_occurs (env := env) t hs.1.1.2
  obtain ⟨f1, f2⟩ := L.exprValue_pow_integer_valued_function g1 g2 (cc.2.2 hcD) (by rwa [cc.1])
  have hu0 : exprValue I P (Function.update env "x" t) u' ≠ 0 := huv.symm ▸ mul_ne_zero hc0 hv0
  have hm : exprValue I P env m + (z : 𝕜) = ((j + z : ℤ) : 𝕜) := by rw [hj]; push_cast; rfl
  have d1 := hm.symm ▸ L.pow.int_defined (exprValue I P (Function.update env "x" t) u') (j + z) hu0
  have d2 := hm.symm ▸ L.pow.int_defined (exprValue I P (Function.update env "x" t) v) (j + z) hv0
  refine ⟨(hc _).2.2 ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨f1, (g3 _).2 ⟨hu, d1⟩, termIsDefined_inv.1.2 ⟨(g3 _).2 ⟨hv, d2⟩, by
      rw [g4, hm, L.pow.pow_int]; exact zpow_ne_zero _ hv0⟩⟩
  · simp only [(hc _).1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, f2,
      cc.1, g4, termIsDefined_inv.2, hm, L.pow.pow_int, huv, mul_zpow]

    rw [mul_inv_cancel_right₀ (zpow_ne_zero _ hv0),
      ← zpow_add₀ hc0, show -z + (j + z) = j by omega]

/-- Split factor `u^(m-k) / (s^k * v^(m-k))` with inverse scale `s = 1/c`. -/
theorem InterpretationLaws.rewriting_holds_of_integral_split_powers_with_inverse_scale
    (L : InterpretationLaws I P) {cs : List Condition} {F C H : Expr} {n : String}
    (u u' v v' c s m : Expr) (k : String) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true)
    (hi : hasCondition cs (.int m) = true)
    (hk : hasCondition cs (.int (.fn k (.cons m .nil))) = true)
    (hC : checkFactorsOfConstant C n [.pow u' (fracPart k m),
      .pow (.pow s (.fn k (.cons m .nil))) (.int (-1)),
      .pow (.pow v (fracPart k m)) (.int (-1))] = true)
    (hr : PowerOfProductSplits I P cs u u' v v' c)
    (sx : containsNoIntegral ["x"] s = true)
    (hsc : ∀ env : String → 𝕜, AllConditionsHold I P env cs → TermIsDefined I P env c → exprValue I P env c ≠ 0 →
      TermIsDefined I P env s ∧ exprValue I P env s = (exprValue I P env c)⁻¹) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  obtain ⟨hn, hc⟩ := checkFactorsOfConstant.exprValue_eq_prod_and_defined_iff (I := I) (P := P) hC
  refine L.reduction_holds_of_integral_scaled_factor u u' v v' c m ts hs hi hn hr ?_
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  intro env hcs j hj hcD hc0 t
  dsimp only
  intro hu hv hv0 huv
  obtain ⟨z, hz⟩ := L.fracPart_spec (hcs.conditionHolds_of_contains_condition hk) hs.1.1.1.2
  obtain ⟨g1, g2, g3, g4⟩ := hz t
  obtain ⟨hsD, hsV⟩ := hsc env hcs hcD hc0
  have ss := L.exprValue_update_of_not_occurs (env := env) t sx
  have hs0 : exprValue I P (Function.update env "x" t) s ≠ 0 := by rw [ss.1, hsV]; exact inv_ne_zero hc0
  obtain ⟨f1, f2⟩ := L.exprValue_pow_integer_valued_function g1 g2 (ss.2.2 hsD) hs0
  have hu0 : exprValue I P (Function.update env "x" t) u' ≠ 0 := huv.symm ▸ mul_ne_zero hc0 hv0
  have hm : exprValue I P env m + (z : 𝕜) = ((j + z : ℤ) : 𝕜) := by rw [hj]; push_cast; rfl
  have d1 := hm.symm ▸ L.pow.int_defined (exprValue I P (Function.update env "x" t) u') (j + z) hu0
  have d2 := hm.symm ▸ L.pow.int_defined (exprValue I P (Function.update env "x" t) v) (j + z) hv0
  refine ⟨(hc _).2.2 ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(g3 _).2 ⟨hu, d1⟩, termIsDefined_inv.1.2 ⟨f1, by rw [f2]; exact zpow_ne_zero _ hs0⟩,
      termIsDefined_inv.1.2 ⟨(g3 _).2 ⟨hv, d2⟩, by
      rw [g4, hm, L.pow.pow_int]; exact zpow_ne_zero _ hv0⟩⟩
  · simp only [(hc _).1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, f2,
      ss.1, hsV, g4, termIsDefined_inv.2, hm, L.pow.pow_int, huv, mul_zpow, inv_zpow, inv_inv]
    rw [mul_left_comm, mul_inv_cancel_right₀ (zpow_ne_zero _ hv0),
      ← zpow_add₀ hc0, show -z + (j + z) = j by omega]

end OSR.Toolkit
