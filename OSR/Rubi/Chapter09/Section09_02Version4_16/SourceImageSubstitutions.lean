module

public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ReductionDerivative
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Substitution domains on the written source chart

Read `defined_near` on the substitution expression restricted to the integrand's domain.
This asks for a full target neighborhood only at images of source neighborhoods, including
at critical points. The zero multiple changes definedness, not the substituted value.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A target-neighborhood guard restricted to the written source `F`. -/
def sourceImageDomain (x u : String) (F g : Expr) : Condition :=
  .pred ⟨"osr1", "defined_near"⟩ x (.args [.fn u (.args [.var x]), .app2 .add g (.app2 .mul (.int 0) F)]) .nil

/-- Unpack the source-local guard without assuming that the target domain is open everywhere. -/
theorem source_image_neighborhood (L : InterpretationLaws I P) (hi : DefinedNearHeadHasItsMeaning I)
    {env : String → 𝕜} {x u : String} {F g : Expr} {t : 𝕜}
    (hc : ConditionHolds I P env (sourceImageDomain x u F g))
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F)
    (hG : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) g)
    (hu : ∀ᶠ v in 𝓝 t, I.ext.fnDefined u [exprValue I P (Function.update env x v) g]) :
    ∀ᶠ y in 𝓝 (exprValue I P (Function.update env x t) g), I.ext.fnDefined u [y] := by
  have h := (L.conditionHoldsWithPowers_iff_conditionHolds env _).2 hc
  simp only [sourceImageDomain, Expr.args, ConditionHoldsWithPowers, DefinedArgumentsWithPowers, true_and] at h
  have key := hi _ _ h.2 t
  simp only [evalBodiesAsFunctionsWithPowers, evalWithPowers, evalArgumentsWithPowers, Int.cast_zero, zero_mul, add_zero,
    Function.update_self, DefinedWithPowers, DefinedArgumentsWithPowers, true_and] at key
  simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hu ⊢
  exact key (hG.and (hF.and hu) |>.mono fun _ ⟨hg, hf, hu⟩ =>
    ⟨⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hg,
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hf⟩, hu⟩)

section
variable (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) (hi : DefinedNearHeadHasItsMeaning I)
include L rd hi

/-- The same substitution with the exact target-domain requirement. -/
theorem InterpretationLaws.substitution_holds_for_function_pow_mul_function_on_source_image : SubstitutionHoldsForAllExponents I P "x"
    [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    sourceImageDomain "x" "u" (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))]
    (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
    (.app2 .mul (.var "b") (.var "I1"))
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))))] := by
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have hU := source_image_neighborhood L hi hc.2.1 hF
  read_rule at hc hF hU ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hs : ∀ {y p : 𝕜}, P.powDefined y (p + 1) → P.pow y (p + 1) = P.pow y p * y ∧ y ≠ 0 := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    exact ⟨by simpa using L.pow.pow_add_int y p 1 h0, h0⟩
  have h0 := hF.self_of_nhds
  have p1 : P.powDefined (I.ext.fn "f" [t]) (env "p" + 1) := by tauto
  have hd := (L.hasDerivAt_pow_comp k1.self_of_nhds (.inr p1)).fun_mul k2.self_of_nhds
  have hv : P.pow (I.ext.fn "f" [t]) (env "p") * (env "a" * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + env "b" * I.ext.fn "f" [t] * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) = env "b" * ((env "p" + 1) * P.pow (I.ext.fn "f" [t]) (env "p" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + P.pow (I.ext.fn "f" [t]) (env "p" + 1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) := by
    have e1 : env "p" + 1 + -1 = env "p" := by ring
    have hb : env "a" = env "b" * (env "p" + 1) := by tauto
    rw [e1, (hs p1).1, hb]
    ring
  specialize hU (hF.mono fun _ h => by tauto) (hF.mono fun _ h => by tauto)
  refine ⟨fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * I.ext.fn "g" [v], _, env "b", hd, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); linear_combination (I.ext.fn "u" [_]) * hv, hF.mono fun v hv Φ => ?_⟩
  read_rule

/-- The same substitution with the exact target-domain requirement. -/
theorem InterpretationLaws.substitution_holds_for_function_mul_function_pow_on_source_image : SubstitutionHoldsForAllExponents I P "x"
    [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.var "b"),
    sourceImageDomain "x" "u" (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))]
    (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
    (.app2 .mul (.var "a") (.var "I1"))
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))] := by
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have hU := source_image_neighborhood L hi hc.2.1 hF
  read_rule at hc hF hU ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hs : ∀ {y p : 𝕜}, P.powDefined y (p + 1) → P.pow y (p + 1) = P.pow y p * y ∧ y ≠ 0 := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    exact ⟨by simpa using L.pow.pow_add_int y p 1 h0, h0⟩
  have h0 := hF.self_of_nhds
  have p2 : P.powDefined (I.ext.fn "g" [t]) (env "q" + 1) := by tauto
  have hd := k1.self_of_nhds.fun_mul (L.hasDerivAt_pow_comp k2.self_of_nhds (.inr p2))
  have hv : P.pow (I.ext.fn "g" [t]) (env "q") * (env "a" * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + env "b" * I.ext.fn "f" [t] * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) = env "a" * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * P.pow (I.ext.fn "g" [t]) (env "q" + 1) + I.ext.fn "f" [t] * ((env "q" + 1) * P.pow (I.ext.fn "g" [t]) (env "q" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t])) := by
    have e2 : env "q" + 1 + -1 = env "q" := by ring
    have hb : env "a" * (env "q" + 1) = env "b" := by tauto
    rw [e2, (hs p2).1, ← hb]
    ring
  specialize hU (hF.mono fun _ h => by tauto) (hF.mono fun _ h => by tauto)
  refine ⟨fun v => I.ext.fn "f" [v] * P.pow (I.ext.fn "g" [v]) (env "q" + 1), _, env "a", hd, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); linear_combination (I.ext.fn "u" [_]) * hv, hF.mono fun v hv Φ => ?_⟩
  read_rule

/-- The same substitution with the exact target-domain requirement. -/
theorem InterpretationLaws.substitution_holds_for_function_pow_mul_function_pow_on_source_image : SubstitutionHoldsForAllExponents I P "x"
    [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    sourceImageDomain "x" "u" (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))]
    (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
    (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))] := by
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have hU := source_image_neighborhood L hi hc.2.2.1 hF
  read_rule at hc hF hU ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hs : ∀ {y p : 𝕜}, P.powDefined y (p + 1) → P.pow y (p + 1) = P.pow y p * y ∧ y ≠ 0 := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    exact ⟨by simpa using L.pow.pow_add_int y p 1 h0, h0⟩
  have h0 := hF.self_of_nhds
  have p1 : P.powDefined (I.ext.fn "f" [t]) (env "p" + 1) := by tauto
  have p2 : P.powDefined (I.ext.fn "g" [t]) (env "q" + 1) := by tauto
  have hp : env "p" + 1 ≠ 0 := by
    have : ¬env "p" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  have hd := (L.hasDerivAt_pow_comp k1.self_of_nhds (.inr p1)).fun_mul (L.hasDerivAt_pow_comp k2.self_of_nhds (.inr p2))
  have hv : (P.pow (I.ext.fn "f" [t]) (env "p") * P.pow (I.ext.fn "g" [t]) (env "q")) * (env "a" * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + env "b" * I.ext.fn "f" [t] * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) = env "a" * (env "p" + 1)⁻¹ * ((env "p" + 1) * P.pow (I.ext.fn "f" [t]) (env "p" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * P.pow (I.ext.fn "g" [t]) (env "q" + 1) + P.pow (I.ext.fn "f" [t]) (env "p" + 1) * ((env "q" + 1) * P.pow (I.ext.fn "g" [t]) (env "q" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t])) := by
    have e1 : env "p" + 1 + -1 = env "p" := by ring
    have e2 : env "q" + 1 + -1 = env "q" := by ring
    have hb : env "a" * (env "q" + 1) = env "b" * (env "p" + 1) := by tauto
    have hb : env "b" = env "a" * (env "p" + 1)⁻¹ * (env "q" + 1) := by
      field_simp
      linear_combination -hb
    rw [e1, e2, (hs p1).1, (hs p2).1, hb]
    field_simp
  specialize hU (hF.mono fun _ h => by tauto) (hF.mono fun _ h => by tauto)
  refine ⟨fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * P.pow (I.ext.fn "g" [v]) (env "q" + 1), _, env "a" * (env "p" + 1)⁻¹, hd, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); linear_combination (I.ext.fn "u" [_]) * hv, hF.mono fun v hv Φ => ?_⟩
  read_rule
  exact hp

end

end OSR.Toolkit
