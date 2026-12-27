module

public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.ReductionDerivative
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Integration by parts with an affine exponential weight -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A varying affine order provides the logarithm from source definedness. -/
def exponentialPartsConditions : List Condition :=
  [.or (.ne (.var "b") (.int 0)) (.defined (.app1 .ln (.var "F")))]

def exponentialPartsBody : Expr :=
  (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))

def exponentialPartsResult : Expr :=
  (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.app1 .ln (.var "F"))) (.var "I1"))))

def exponentialPartsIntegrands : List (String × Expr) :=
  [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")]))))]

theorem reductionHoldsForAllExponents_exponential_parts {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (B : ExponentialBaseLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" exponentialPartsConditions
      exponentialPartsBody exponentialPartsResult exponentialPartsIntegrands := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  dsimp only [exponentialPartsConditions, exponentialPartsBody, exponentialPartsResult,
    exponentialPartsIntegrands] at hc hF ⊢
  read_rule at hc hF ⊢
  have qD : ∀ᶠ v in 𝓝 t, P.powDefined (env "F") (env "a" + env "b" * v) :=
    hF.mono fun _ h => h.1.1.resolve_left (by simp)
  have hl : I.lnDefined (env "F") := hc.elim
    (fun hb => (B.defined (env "F") (env "a") (env "b") 0 t
      (qD.mono fun v h => by simpa only [zero_mul, add_zero] using h) (.inl hb)).1) id
  let U : 𝕜 → 𝕜 := fun v => env "c" * P.pow (env "F") (env "a" + env "b" * v)
  let W : 𝕜 → 𝕜 := fun v => P.pow (U v) (env "p")
  let g : 𝕜 → 𝕜 := fun v => I.ext.fn "g" [v]
  let A := env "b" * env "p" * I.ln (env "F")
  have hA : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have hU : HasDerivAt U (U t * (I.ln (env "F") * env "b")) t := by
    exact ((B.hasDerivAt_pow_comp L.fn hA qD).const_mul (env "c")).congr_deriv (by dsimp [U]; ring)
  have hW : HasDerivAt W (A * W t) t := by
    have ht : P.powDefined (U t) (env "p") := hF.self_of_nhds.1.2
    refine (hasDerivAt_pow_of_hasDerivAt L.pow hU ht).congr_deriv ?_
    have hu := L.pow.ne_zero _ _ ht
    dsimp [A, W]
    field_simp
  obtain ⟨gD, hg⟩ := (rd.dom _ _).1 hF.self_of_nhds.2.2
  have gd := rd.derivative_head_defined_and_eq_at gD hg
  refine ⟨fun v => W v * g v, _, -1 * A,
    hW.fun_mul gd.2, ?_, ?_⟩
  · dsimp [W, U, g, A]
    ring
  · filter_upwards [hF, gD] with v h hg
    refine ⟨⟨h.1, hg⟩, fun Φ => ⟨⟨⟨h.1, hg⟩, hl⟩, ?_⟩⟩
    dsimp [W, U, g, A]
    ring

end OSR.Toolkit
