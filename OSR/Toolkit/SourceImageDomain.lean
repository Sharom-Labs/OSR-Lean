module

public import OSR.Toolkit.SubstitutionDomain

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

/-- Constant inner functions; `u` has an isolated extra domain point at `-2`. -/
noncomputable def sourceImageSample (𝕜 : Type) [RCLike 𝕜] : HeadInterpretation 𝕜 := {
  HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
    (⟨"osr1", "defined_near"⟩, Heads.definedNearMeaning)] with
  fn := fun s xs => if s = "u" then 2 + xs.headD 0 else 1
  fnDefined := fun s xs => if s = "u" then 0 < RCLike.re (xs.headD 0) ∨ xs.headD 0 = -2 else True }

def sourceImageSampleEnv {𝕜 : Type} [Zero 𝕜] [One 𝕜] (s : String) : 𝕜 :=
  if s = "a" || s = "b" then 1 else 0

end OSR.Toolkit
