module

public import OSR.Rubi.Chapter05.Section05_01_06.ProofsRules009To022InClosedFormPart2
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules009To022
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals
import OSR.FractionalPower.WithExt
import OSR.Rewrite
import OSR.Toolkit.VariableExcludedPoints

@[expose] public noncomputable section

/-! # Negative real Fresnel scales by reflection of the inverse angle -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- Reflect the input to arccos and the sign of its affine coefficient.
Only the result is changed: the written integrand is retained verbatim. -/
def arccosReflectedScale (r opposite : CalculusRule) (id : String) : CalculusRule :=
  { r with
    id := id
    conditions := [.gt (.int 0) (.var "b"), .ne (.var "d") (.int 0)]
    result := opposite.result.subst [("a", .app2 .add (.var "a") (.app2 .mul (.var "b") (.const .pi))),
      ("b", .app2 .mul (.int (-1)) (.var "b")), ("d", .app2 .mul (.int (-1)) (.var "d"))] }

local macro "arccos_scale" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, Function.update, undefinedAtZerosOf, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, intValue_real_two, intValue_real_neg_one, Real.rpow_neg_one,
    Real.rpow_two, Expr.subst, Expr.substituteInArguments, Substitution.apply, Substitution.find?] $[$l]?)

-- Both reflected endpoints and all three powers have the same transport proof.
local macro "prove_arccos_reflection" "(" rule:term "," src:term "," opp:term "," proof:term "," edge:term "," other:term ")" : tactic => do
  let r ← `(Lean.Parser.Tactic.simpLemma| $rule:term)
  let a ← `(Lean.Parser.Tactic.simpLemma| $src:term)
  let b ← `(Lean.Parser.Tactic.simpLemma| $opp:term)
  `(tactic| (
    refine ⟨($proof).1, fun E hE => ?_⟩
    let q := $rule
    change q.HoldsAwayFromExcludedPointsWithPowers _ _
    refine ⟨excludedPointsAreIsolated_var, ?_⟩
    intro env hc t hsrc
    let env' (s : String) := if s = "a" then env "a" + env "b" * Real.pi else
      if s = "b" then -env "b" else if s = "d" then -env "d" else env s
    have hb : env "b" < 0 := by
      have h := hc (.gt (.int 0) (.var "b")) (by simp [q, $r, arccosReflectedScale])
      arccos_scale [q] at h
      exact h
    have hd : env "d" ≠ 0 := by
      have h := hc (.ne (.var "d") (.int 0)) (by simp [q, $r, arccosReflectedScale])
      arccos_scale [q] at h
      exact h
    have hh : 0 < -env "b" := neg_pos.mpr hb
    have hC : ∀ k ∈ ($opp).conditions, ConditionHoldsWithPowers
        (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env' k := by
      arccos_scale [$b,
        env', hd, hb.ne, hh.le, (Real.sqrt_pos.2 hh).ne']
    have hA (x : ℝ) : ($other + -(env "d" * x^2)) = -($edge + env "d" * x^2) := by ring
    have hU (x : ℝ) : env "a" + env "b" * Real.pi +
        -(env "b" * Real.arccos ($other + -(env "d" * x^2))) =
        env "a" + env "b" * Real.arccos ($edge + env "d" * x^2) := by
      rw [hA, Real.arccos_neg]; ring
    have hs : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env' "x" x) (undefinedAtZerosOf ($opp).body ($opp).excluded) := by
      arccos_scale [q, $r, env', arccosReflectedScale, $a, $b] at hsrc ⊢
      simp only [← eventually_and] at hsrc ⊢
      filter_upwards [hsrc] with x h
      have hu := hU x
      first
        | obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
          exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, h₄⟩
        | obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
          refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, ?_⟩, h₅⟩
          simp only [hU]
          exact h₄.imp_right (fun h => h.imp_left (fun h => by linarith))
        | obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
          refine ⟨⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩, h₅⟩
          · simp only [hU]
            exact h₃.imp_right (fun h => h.imp_left (fun h => by linarith))
          · simpa only [hU] using h₄
    have h := (($proof).2 E hE).2 env' hC t hs
    refine ⟨?_, ?_⟩
    · have hd := h.1
      arccos_scale [q, $r, env', arccosReflectedScale, $a, $b] at hd ⊢
      exact hd
    · have h' := h.2
      arccos_scale [q, $r, env', arccosReflectedScale, $a, $b] at h' ⊢
      exact h'.congr_deriv (by rw [hU])
  ))

/-- Use the reflected inverse angle to keep the Fresnel scale real. -/
def rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle : CalculusRule :=
  arccosReflectedScale rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate
    "integration.rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle"

def rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads : List HeadSemantics := rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle_holds_real :
    rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.HoldsForAllExponentsWithHeads rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads .real := by
  prove_arccos_reflection (rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle,
    rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate,
    rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real, 1, (-1))

/-- Use the reflected inverse angle to keep the Fresnel scale real. -/
def rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle : CalculusRule :=
  arccosReflectedScale rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate
    "integration.rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle"

def rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads : List HeadSemantics := rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle_holds_real :
    rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.HoldsForAllExponentsWithHeads rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads .real := by
  prove_arccos_reflection (rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle,
    rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedForm, rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate,
    rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real, (-1), 1)

/-- Use the reflected inverse angle to keep the Fresnel scale real. -/
def rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle : CalculusRule :=
  arccosReflectedScale rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate
    "integration.rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle"

def rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads : List HeadSemantics := rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle_holds_real :
    rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.HoldsForAllExponentsWithHeads rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads .real := by
  prove_arccos_reflection (rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle,
    rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate,
    rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real, 1, (-1))

/-- Use the reflected inverse angle to keep the Fresnel scale real. -/
def rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle : CalculusRule :=
  arccosReflectedScale rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate
    "integration.rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle"

def rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads : List HeadSemantics := rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle_holds_real :
    rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.HoldsForAllExponentsWithHeads rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads .real := by
  prove_arccos_reflection (rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle,
    rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedForm, rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate,
    rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real, (-1), 1)

/-- Use the reflected inverse angle to keep the Fresnel scale real. -/
def rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle : CalculusRule :=
  arccosReflectedScale rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate
    "integration.rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle"

def rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads : List HeadSemantics := rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle_holds_real :
    rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.HoldsForAllExponentsWithHeads rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads .real := by
  prove_arccos_reflection (rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle,
    rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate,
    rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real, 1, (-1))

/-- Use the reflected inverse angle to keep the Fresnel scale real. -/
def rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle : CalculusRule :=
  arccosReflectedScale rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate
    "integration.rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle"

def rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads : List HeadSemantics := rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads

theorem rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle_holds_real :
    rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.HoldsForAllExponentsWithHeads rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle.heads .real := by
  prove_arccos_reflection (rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormByReflectingAngle,
    rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedForm, rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate,
    rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_real, (-1), 1)

end OSR.Rubi
