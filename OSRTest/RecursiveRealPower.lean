module

public import OSRTest.PositivePower
import Aesop.Frontend.Tactic
import Aesop.Main

@[expose] public section

/-! Test-only recursive real-power interpreter. It is not an OSR mapping. -/

namespace OSRTest.RecursiveRealPower

open OSR OSRTest.PositivePower

noncomputable def evalCandidate (env : String → ℝ) : Expr → ℝ
  | .var n => env n
  | .int z => (z : ℝ)
  | .const .pi => FieldInterpretation.real.pi
  | .app1 .neg a => -evalCandidate env a
  | .app1 .sin a => FieldInterpretation.real.sin (evalCandidate env a)
  | .app1 .cos a => FieldInterpretation.real.cos (evalCandidate env a)
  | .app1 .tan a => FieldInterpretation.real.tan (evalCandidate env a)
  | .app1 .arctan a => FieldInterpretation.real.arctan (evalCandidate env a)
  | .app1 .exp a => FieldInterpretation.real.exp (evalCandidate env a)
  | .app1 .ln a => FieldInterpretation.real.ln (evalCandidate env a)
  | .app1 o a => FieldInterpretation.real.fn o (evalCandidate env a)
  | .app2 .add a b => evalCandidate env a + evalCandidate env b
  | .app2 .sub a b => evalCandidate env a - evalCandidate env b
  | .app2 .mul a b => evalCandidate env a * evalCandidate env b
  | .app2 .div a b => evalCandidate env a / evalCandidate env b
  | .app2 .root a b => FieldInterpretation.real.root (evalCandidate env a) (evalCandidate env b)
  | .pow a e => Real.rpow (evalCandidate env a) (evalCandidate env e)
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => 0

noncomputable def DefinedCandidate (env : String → ℝ) : Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .tan a => DefinedCandidate env a ∧ FieldInterpretation.real.tanDefined (evalCandidate env a)
  | .app1 .arctan a => DefinedCandidate env a ∧ FieldInterpretation.real.arctanDefined (evalCandidate env a)
  | .app1 .ln a => DefinedCandidate env a ∧ FieldInterpretation.real.lnDefined (evalCandidate env a)
  | .app1 .exp a => DefinedCandidate env a
  | .app1 .neg a => DefinedCandidate env a
  | .app1 .sin a => DefinedCandidate env a
  | .app1 .cos a => DefinedCandidate env a
  | .app1 o a => DefinedCandidate env a ∧ FieldInterpretation.real.fnDefined o (evalCandidate env a)
  | .app2 .div a b => DefinedCandidate env a ∧ DefinedCandidate env b ∧ evalCandidate env b ≠ 0
  | .app2 .root a b => DefinedCandidate env a ∧ DefinedCandidate env b ∧
      FieldInterpretation.real.rootDefined (evalCandidate env a) (evalCandidate env b)
  | .app2 .add a b => DefinedCandidate env a ∧ DefinedCandidate env b
  | .app2 .sub a b => DefinedCandidate env a ∧ DefinedCandidate env b
  | .app2 .mul a b => DefinedCandidate env a ∧ DefinedCandidate env b
  | .pow a e => DefinedCandidate env a ∧ DefinedCandidate env e ∧
      CandidatePowerDefined (evalCandidate env a) (evalCandidate env e)
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => False

/-- Existing defined expressions keep their definedness and value. -/
theorem old_recursive_compatibility (env : String → ℝ) (e : Expr) :
    Defined FieldInterpretation.real env e →
      DefinedCandidate env e ∧ evalCandidate env e = eval FieldInterpretation.real env e := by
  induction e with
  | var n => simp [Defined, DefinedCandidate, evalCandidate, eval]
  | int n => simp [Defined, DefinedCandidate, evalCandidate, eval]
  | const c => cases c; simp [Defined, DefinedCandidate, evalCandidate, eval]
  | app1 op a ih =>
      cases op <;> simp only [Defined, DefinedCandidate, evalCandidate, eval] at * <;> aesop
  | app2 op a b iha ihb =>
      cases op <;> simp only [Defined, DefinedCandidate, evalCandidate, eval] at * <;> aesop
  -- `FieldInterpretation.real` interprets none of the open constructs
  | nil | cons _ _ | head _ _ | fn _ _ | bind _ _ _ _ =>
      intro h; simp [Defined, FieldInterpretation.real, HeadInterpretation.none] at h
  | pow a e iha ihe =>
      intro h
      obtain ⟨ha, he, n, hn, hne⟩ := h
      obtain ⟨hca, hva⟩ := iha ha
      obtain ⟨hce, hve⟩ := ihe he
      have hv := (intValue?_eq_some_iff _ _).1 hn
      constructor
      · exact ⟨hca, hce, Or.inr ⟨n, hve.trans hv, fun hnneg => by
          rw [hva]; exact hne hnneg⟩⟩
      · change Real.rpow (evalCandidate env a) (evalCandidate env e) = _
        rw [hva, hve, hv]
        calc
          _ = eval FieldInterpretation.real env a ^ n := Real.rpow_intCast _ _
          _ = _ := (eval_pow_of_toInt?_eq_some hn).symm

/-- A nested fractional power, with no component expansion. -/
def nestedPower : Expr :=
  .pow (.pow (.int 2) (.app2 .div (.int 1) (.int 2))) (.int 2)

theorem nested_fractional_power_defined : DefinedCandidate (fun _ => 0) nestedPower := by
  simp only [nestedPower, DefinedCandidate, evalCandidate]
  refine ⟨⟨trivial, ⟨trivial, trivial, by norm_num⟩, Or.inl (by norm_num)⟩,
    trivial, Or.inl ?_⟩
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem nested_fractional_power_positive : 0 < evalCandidate (fun _ => 0) nestedPower := by
  simp only [nestedPower, evalCandidate]
  exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) _

end OSRTest.RecursiveRealPower
