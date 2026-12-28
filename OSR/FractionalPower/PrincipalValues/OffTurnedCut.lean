module

public import OSR.FractionalPower.PrincipalValues.InverseFunctionsOfConstants
public import OSR.FractionalPower.PrincipalValues.TurnedBranch

@[expose] public section

/-!
# Where the turned branch has the principal values

`Expr.branchedParts` lists the logarithms, roots, and powers in an expression.  If none of their arguments lies between
the negative reals and the turned cut (`IsOffTurnedCut`), then the turned branch gives the expression its principal value,
and it is defined exactly where the principal value exists (`turned_value_and_domain`).  The inverse functions are not turned, so this
is about `PrincipalDomain.complexRoots`: their constant arguments stay off the cuts too.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- No logarithm and no root anywhere, also not in the body of a binder. -/
def _root_.OSR.Expr.hasNoLogOrRoot : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 .ln _ | .app2 .root _ _ => false
  | .app1 _ a | .head _ a | .fn _ a => a.hasNoLogOrRoot
  | .app2 _ a b | .pow a b | .cons a b => a.hasNoLogOrRoot && b.hasNoLogOrRoot
  | .bind _ _ b a => b.hasNoLogOrRoot && a.hasNoLogOrRoot

/-- The bodies of the binders have no logarithm and no root. -/
def _root_.OSR.Expr.bodiesHaveNoLogOrRoot : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 _ a | .head _ a | .fn _ a => a.bodiesHaveNoLogOrRoot
  | .app2 _ a b | .pow a b | .cons a b => a.bodiesHaveNoLogOrRoot && b.bodiesHaveNoLogOrRoot
  | .bind _ _ b a => b.hasNoLogOrRoot && a.bodiesHaveNoLogOrRoot

/-- An integer, written as one. -/
def _root_.OSR.Expr.isIntegerLiteral : Expr → Bool
  | .int _ => true
  | _ => false

/-- The logarithms, the roots, and the powers with another exponent than an integer literal. -/
def _root_.OSR.Expr.branchedParts : Expr → List Expr
  | .var _ | .int _ | .const _ | .nil => []
  | .app1 .ln a => .app1 .ln a :: a.branchedParts
  | .app2 .root a b => .app2 .root a b :: (a.branchedParts ++ b.branchedParts)
  | .pow a p => (if p.isIntegerLiteral then [] else [.pow a p]) ++ (a.branchedParts ++ p.branchedParts)
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => a.branchedParts
  | .app2 _ a b | .cons a b => a.branchedParts ++ b.branchedParts

/-- `u` is 0, or its angle is not between the negative reals and the cut that is turned by `δ`. -/
def OffTurnedCut (δ : ℝ) (u : ℂ) : Prop := u = 0 ∨ δ - Real.pi < u.arg

section

variable (E : HeadInterpretation ℂ)

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- The argument of a logarithm, root, or power is off the turned cut, or the exponent is an integer. -/
def IsOffTurnedCut (δ : ℝ) (ρ : String → ℂ) : Expr → Prop
  | .app1 .ln a => OffTurnedCut δ (evalWithPowers J Q ρ a)
  | .app2 .root a _ => OffTurnedCut δ (evalWithPowers J Q ρ a)
  | .pow a p => OffTurnedCut δ (evalWithPowers J Q ρ a) ∨ ∃ k : ℤ, evalWithPowers J Q ρ p = k
  | _ => True

variable {E} {δ : ℝ}

theorem turnedPower_eq_cpow_of_offTurnedCut (h0 : 0 < δ) {u : ℂ} (h : OffTurnedCut δ u) (p : ℂ) :
    turnedPower δ u p = u ^ p := by
  by_cases hu : u = 0
  · rw [hu, turnedPower_zero]
  · exact turnedPower_eq_cpow hu (by linarith [h.resolve_left hu]) (by linarith [Complex.arg_le_pi u]) p

theorem turnedLog_eq_log_of_offTurnedCut (h0 : 0 < δ) {u : ℂ} (h : OffTurnedCut δ u) : turnedLog δ u = Complex.log u := by
  by_cases hu : u = 0
  · simp [hu, turnedLog]
  · exact turnedLog_eq_log hu (by linarith [h.resolve_left hu]) (by linarith [Complex.arg_le_pi u])

theorem mul_turn_mem_slitPlane_of_offTurnedCut (h0 : 0 < δ) {u : ℂ} (h : OffTurnedCut δ u) (hu : u ≠ 0) :
    u * turn δ ∈ Complex.slitPlane :=
  mul_turn_mem_slitPlane hu (by linarith [h.resolve_left hu]) (by linarith [Complex.arg_le_pi u])

/-- Without logarithms and roots, the meaning that the bodies of binders have does not depend on the branch. -/
theorem eval_turned (e : Expr) : e.hasNoLogOrRoot = true →
    (∀ ρ, eval (FieldInterpretation.turned E δ) ρ e = eval J ρ e) ∧
    (∀ ρ, Defined (FieldInterpretation.turned E δ) ρ e ↔ Defined J ρ e) ∧
    (∀ ρ, evalArguments (FieldInterpretation.turned E δ) ρ e = evalArguments J ρ e) ∧
    (∀ ρ, DefinedArguments (FieldInterpretation.turned E δ) ρ e ↔ DefinedArguments J ρ e) ∧
    (∀ ρ x, evalBodies (FieldInterpretation.turned E δ) ρ x e = evalBodies J ρ x e) ∧
    (∀ ρ x, evalBodiesAsFunctions (FieldInterpretation.turned E δ) ρ x e = evalBodiesAsFunctions J ρ x e) ∧
    (∀ ρ x, DefinedSomewhere (FieldInterpretation.turned E δ) ρ x e ↔ DefinedSomewhere J ρ x e) := by
  induction e with
  | var | int | const | nil => 
    intro _
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
      first
        | rfl
        | simp only [eval, Defined, evalArguments, DefinedArguments, evalBodies, evalBodiesAsFunctions, DefinedSomewhere]; done
        | (rename_i c _; cases c; rfl)
  | app1 o a ih =>
    intro h
    have hn : a.hasNoLogOrRoot = true := by cases o <;> first | exact h | cases h
    obtain ⟨h1, h2, -⟩ := ih hn
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · cases o <;> first | (simp only [eval, h1] <;> rfl) | cases h
    · cases o <;> first | (simp only [Defined, h1, h2] <;> rfl) | cases h
    all_goals simp only [evalArguments, DefinedArguments, evalBodies, evalBodiesAsFunctions, DefinedSomewhere]
  | app2 o a b iha ihb =>
    intro h
    have hn : a.hasNoLogOrRoot = true ∧ b.hasNoLogOrRoot = true := by
      cases o <;> first | exact Bool.and_eq_true_iff.1 h | cases h
    obtain ⟨a1, a2, -⟩ := iha hn.1
    obtain ⟨b1, b2, -⟩ := ihb hn.2
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · cases o <;> first | (simp only [eval, a1, b1]; done) | cases h
    · cases o <;> first | (simp only [Defined, b1, a2, b2]; done) | cases h
    all_goals simp only [evalArguments, DefinedArguments, evalBodies, evalBodiesAsFunctions, DefinedSomewhere]
  | pow a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, a2, -⟩ := iha ha
    obtain ⟨b1, b2, -⟩ := ihb hb
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · simp only [eval, a1, b1]; rfl
    · simp only [Defined, a1, b1, a2, b2]; rfl
    all_goals simp only [evalArguments, DefinedArguments, evalBodies, evalBodiesAsFunctions, DefinedSomewhere]
  | cons a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, a2, -⟩ := iha ha
    obtain ⟨-, -, b3, b4, b5, b6, b7⟩ := ihb hb
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · simp only [eval]
    · simp only [Defined]
    · simp only [evalArguments, a1, b3]
    · simp only [DefinedArguments, a2, b4]
    · simp only [evalBodies, a1, b5]
    · simp only [evalBodiesAsFunctions, a1, a2, b6]
    · simp only [DefinedSomewhere, a2, b7]
  | head s a ih | fn s a ih =>
    intro h
    obtain ⟨-, -, a3, a4, -⟩ := ih h
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · simp only [eval, a3]; rfl
    · simp only [Defined, a3, a4]; rfl
    all_goals simp only [evalArguments, DefinedArguments, evalBodies, evalBodiesAsFunctions, DefinedSomewhere]
  | bind s x b a ihb ih =>
    intro h
    obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨-, -, a3, a4, -⟩ := ih ha
    obtain ⟨-, -, -, -, b5, b6, b7⟩ := ihb hb
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · simp only [eval, a3, b5]; rfl
    · simp only [Defined, a3, a4, b6, b7]; rfl
    all_goals simp only [evalArguments, DefinedArguments, evalBodies, evalBodiesAsFunctions, DefinedSomewhere]

theorem turned_value_and_domain (h0 : 0 < δ) (ρ : String → ℂ) (e : Expr) : e.bodiesHaveNoLogOrRoot = true →
    (∀ q ∈ e.branchedParts, IsOffTurnedCut E δ ρ q) →
    evalWithPowers _ (PowerExtension.turned E δ) ρ e = evalWithPowers J Q ρ e ∧
    (DefinedWithPowers _ (PowerExtension.turned E δ) ρ e ↔ HasValueOffCuts J Q .complexRoots [] ρ e) ∧
    evalArgumentsWithPowers _ (PowerExtension.turned E δ) ρ e = evalArgumentsWithPowers J Q ρ e ∧
    (DefinedArgumentsWithPowers _ (PowerExtension.turned E δ) ρ e ↔ ArgumentsHaveValuesOffCuts J Q .complexRoots [] ρ e) := by
  have hv : ∀ a : Expr, a.variesWith [] = false := fun a => by simp [Expr.variesWith]
  induction e with
  | var | int | nil =>
    intro _ _
    simp [evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | const c =>
    intro _ _
    cases c
    simp [evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
    rfl
  | app1 o a ih =>
    intro hb hq
    have hq' : ∀ q ∈ a.branchedParts, IsOffTurnedCut E δ ρ q := fun q h => hq q (by
      cases o <;> first | exact h | exact List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2, -⟩ := ih hb hq'
    refine ⟨?_, ?_, by simp only [evalArgumentsWithPowers], by simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]⟩
    · by_cases ho : o = .ln
      · subst ho
        simp only [evalWithPowers, h1]
        exact turnedLog_eq_log_of_offTurnedCut h0 (hq _ (List.mem_cons_self ..))
      · cases o <;> first | exact absurd rfl ho | (simp only [evalWithPowers, h1] <;> rfl)
    · cases o <;> simp only [DefinedWithPowers, HasValueOffCuts, h1, h2, hv] <;> rfl
  | app2 o a b iha ihb =>
    intro hb hq
    obtain ⟨hba, hbb⟩ := Bool.and_eq_true_iff.1 hb
    have hq' : ∀ q ∈ a.branchedParts ++ b.branchedParts, IsOffTurnedCut E δ ρ q := fun q h => hq q (by
      cases o <;> first | exact h | exact List.mem_cons_of_mem _ h)
    obtain ⟨a1, a2, -⟩ := iha hba fun q h => hq' q (List.mem_append_left _ h)
    obtain ⟨b1, b2, -⟩ := ihb hbb fun q h => hq' q (List.mem_append_right _ h)
    refine ⟨?_, ?_, by simp only [evalArgumentsWithPowers], by simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]⟩
    · by_cases ho : o = .root
      · subst ho
        simp only [evalWithPowers, a1, b1]
        exact turnedPower_eq_cpow_of_offTurnedCut h0 (hq _ (List.mem_cons_self ..)) _
      · cases o <;> first | exact absurd rfl ho | (simp only [evalWithPowers, a1, b1]; done)
    · by_cases ho : o = .root
      · subst ho
        have hc : OffTurnedCut δ (evalWithPowers J Q ρ a) := hq _ (List.mem_cons_self ..)
        simp only [DefinedWithPowers, HasValueOffCuts, a1, b1, a2, b2, hv]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        by_cases hu : evalWithPowers J Q ρ a = 0
        · exact .inr hu
        · exact .inl (mul_turn_mem_slitPlane_of_offTurnedCut h0 hc hu)
      · cases o <;> first | exact absurd rfl ho | (simp only [DefinedWithPowers, HasValueOffCuts, b1, a2, b2]; done)
  | pow a p iha ihp =>
    intro hb hq
    obtain ⟨hba, hbp⟩ := Bool.and_eq_true_iff.1 hb
    obtain ⟨a1, a2, -⟩ := iha hba fun q h => hq q (List.mem_append_right _ (List.mem_append_left _ h))
    obtain ⟨p1, p2, -⟩ := ihp hbp fun q h => hq q (List.mem_append_right _ (List.mem_append_right _ h))
    have hc : OffTurnedCut δ (evalWithPowers J Q ρ a) ∨ ∃ k : ℤ, evalWithPowers J Q ρ p = k := by
      by_cases hi : p.isIntegerLiteral = true
      · cases p with
        | int n => exact .inr ⟨n, by simp only [evalWithPowers]⟩
        | _ => simp [Expr.isIntegerLiteral] at hi
      · exact hq (.pow a p) (List.mem_append_left _ (by simp [hi]))
    refine ⟨?_, ?_, by simp only [evalArgumentsWithPowers], by simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]⟩
    · simp only [evalWithPowers, a1, p1]
      rcases hc with hc | ⟨k, hk⟩
      · exact turnedPower_eq_cpow_of_offTurnedCut h0 hc _
      · rw [hk]
        exact (turnedPower_intCast δ _ k).trans (Complex.cpow_intCast _ k).symm
    · simp only [DefinedWithPowers, HasValueOffCuts, a1, p1, a2, p2, hv]
      refine and_congr_right fun _ => and_congr_right fun _ => or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
      · exact h.elim (fun h => left_ne_zero_of_mul (Complex.slitPlane_ne_zero h)) (·.1)
      · exact hc.imp (fun hc => mul_turn_mem_slitPlane_of_offTurnedCut h0 hc h) fun hk => ⟨h, hk⟩
  | cons a b iha ihb =>
    intro hb hq
    obtain ⟨hba, hbb⟩ := Bool.and_eq_true_iff.1 hb
    obtain ⟨a1, a2, -⟩ := iha hba fun q h => hq q (List.mem_append_left _ h)
    obtain ⟨-, -, b3, b4⟩ := ihb hbb fun q h => hq q (List.mem_append_right _ h)
    simp only [evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts,
      a1, a2, b3, b4, and_self]
  | head s a ih | fn s a ih =>
    intro hb hq
    obtain ⟨-, -, a3, a4⟩ := ih hb hq
    refine ⟨?_, ?_, by simp only [evalArgumentsWithPowers], by simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]⟩
    · simp only [evalWithPowers, a3]; rfl
    · simp only [DefinedWithPowers, HasValueOffCuts, a3, a4]; rfl
  | bind s x b a _ ih =>
    intro hb hq
    obtain ⟨hbb, hba⟩ := Bool.and_eq_true_iff.1 hb
    obtain ⟨-, -, a3, a4⟩ := ih hba hq
    obtain ⟨-, -, -, -, b5, b6, b7⟩ := eval_turned (E := E) (δ := δ) b hbb
    refine ⟨?_, ?_, by simp only [evalArgumentsWithPowers], by simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]⟩
    · simp only [evalWithPowers, a3, b5]; rfl
    · simp only [DefinedWithPowers, HasValueOffCuts, a3, a4, b6, b7]; rfl

end

end OSR.FractionalPower
