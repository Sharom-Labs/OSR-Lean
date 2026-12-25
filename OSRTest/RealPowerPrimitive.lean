module

public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Rule
public import OSRTest.RecursiveRealPower
import OSR.Rubi.Chapter01.Section01_01_01_01.RuleLemmas

@[expose] public section

/-! Local test of an OSR expression under the candidate interpretation. -/

namespace OSRTest.RealPowerPrimitive

open OSR OSRTest.PositivePower OSRTest.RecursiveRealPower Filter Topology

def powerBody : Expr := .pow (.var "x") (.var "m")
def powerResult : Expr :=
  .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))
    (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))

-- Match the existing published rule's actual expressions, not merely an equivalent formula.
example : powerBody = Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.body := rfl
example : powerResult = Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result := rfl

/-- On the positive half-line, the candidate OSR expressions have the expected derivative. -/
theorem candidate_power_primitive (env : String → ℝ) (t : ℝ)
    (ht : 0 < t) (hp : env "m" ≠ -1) :
    DefinedCandidate (Function.update env "x" t) powerBody ∧
    DefinedCandidate (Function.update env "x" t) powerResult ∧
    HasDerivAt (fun v => evalCandidate (Function.update env "x" v) powerResult)
      (evalCandidate (Function.update env "x" t) powerBody) t := by
  have hp' : env "m" + 1 ≠ 0 := by
    intro h
    apply hp
    linarith
  constructor
  · simp [powerBody, DefinedCandidate, evalCandidate, Function.update,
      CandidatePowerDefined, ht]
  constructor
  · simp only [powerResult, DefinedCandidate, evalCandidate, Function.update]
    refine ⟨⟨trivial, ⟨trivial, trivial⟩, Or.inl ht⟩, ?_⟩
    exact ⟨⟨trivial, trivial⟩, trivial,
      Or.inr ⟨-1, by norm_num, fun _ => by simpa using hp'⟩⟩
  · simpa [powerResult, powerBody, evalCandidate, Function.update,
      Real.rpow_neg_one, div_eq_mul_inv] using
      positive_power_primitive (env "m") t ht hp

/-- The replacement is defined throughout a neighborhood, as calculus rules require. -/
theorem candidate_power_primitive_neighborhood (env : String → ℝ) (t : ℝ)
    (ht : 0 < t) (hp : env "m" ≠ -1) :
    (∀ᶠ v in 𝓝 t, DefinedCandidate (Function.update env "x" v) powerResult) ∧
    HasDerivAt (fun v => evalCandidate (Function.update env "x" v) powerResult)
      (evalCandidate (Function.update env "x" t) powerBody) t := by
  constructor
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with v hv
    exact (candidate_power_primitive env v hv hp).2.1
  · exact (candidate_power_primitive env t ht hp).2.2

/-- For an integer exponent the candidate adds no points to this integrand's domain. -/
theorem integer_body_candidate_implies_old (env : String → ℝ) (n : ℤ)
    (hn : env "m" = n) (v : ℝ)
    (h : DefinedCandidate (Function.update env "x" v) powerBody) :
    Defined FieldInterpretation.real (Function.update env "x" v) powerBody := by
  have hdomain : CandidatePowerDefined v (env "m") := by
    simpa [powerBody, DefinedCandidate, evalCandidate, Function.update] using h
  have hnonzero : n < 0 → v ≠ 0 := by
    rcases hdomain with hpos | ⟨k, hk, hkne⟩
    · exact fun _ => ne_of_gt hpos
    · have heq : k = n := by exact_mod_cast (hk.symm.trans hn)
      subst k
      exact hkne
  have hi : intValue? (env "m") = some n := (intValue?_eq_some_iff _ _).2 hn
  have hpow : ∃ k, FieldInterpretation.real.toInt? (env "m") = some k ∧ (k < 0 → v ≠ 0) :=
    ⟨n, hi, hnonzero⟩
  simpa [powerBody, Defined, eval, Function.update] using hpow

/-- For integer exponents the existing certificate transfers, including negative bases and zero. -/
theorem candidate_power_primitive_integer (env : String → ℝ) (t : ℝ) (n : ℤ)
    (hn : env "m" = n) (hp : env "m" ≠ -1)
    (hF : ∀ᶠ v in 𝓝 t, DefinedCandidate (Function.update env "x" v) powerBody) :
    (∀ᶠ v in 𝓝 t, DefinedCandidate (Function.update env "x" v) powerResult) ∧
    HasDerivAt (fun v => evalCandidate (Function.update env "x" v) powerResult)
      (evalCandidate (Function.update env "x" t) powerBody) t := by
  have hFold : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) powerBody := by
    filter_upwards [hF] with v hv
    exact integer_body_candidate_implies_old env n hn v hv
  have hc : ∀ c ∈ Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.conditions, c.Holds FieldInterpretation.real env := by
    simp [Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm, Condition.Holds, Defined, eval, hp]
  have hold := Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real env hc t hFold
  have heqF := (old_recursive_compatibility (Function.update env "x" t)
    powerBody hFold.self_of_nhds).2
  have heqG : (fun v => evalCandidate (Function.update env "x" v) powerResult) =ᶠ[𝓝 t]
      (fun v => eval FieldInterpretation.real (Function.update env "x" v) powerResult) := by
    filter_upwards [hold.1] with v hv
    exact (old_recursive_compatibility (Function.update env "x" v) powerResult hv).2
  constructor
  · filter_upwards [hold.1] with v hv
    exact (old_recursive_compatibility (Function.update env "x" v) powerResult hv).1
  · have hd := hold.2.congr_of_eventuallyEq heqG
    change HasDerivAt (fun v => evalCandidate (Function.update env "x" v) powerResult)
      (eval FieldInterpretation.real (Function.update env "x" t) powerBody) t at hd
    rw [← heqF] at hd
    exact hd

/-- The existing power rule holds in the test interpreter over its whole real domain. -/
theorem candidate_power_full (env : String → ℝ) (t : ℝ)
    (hp : env "m" ≠ -1)
    (hF : ∀ᶠ v in 𝓝 t, DefinedCandidate (Function.update env "x" v) powerBody) :
    (∀ᶠ v in 𝓝 t, DefinedCandidate (Function.update env "x" v) powerResult) ∧
    HasDerivAt (fun v => evalCandidate (Function.update env "x" v) powerResult)
      (evalCandidate (Function.update env "x" t) powerBody) t := by
  by_cases ht : 0 < t
  · exact candidate_power_primitive_neighborhood env t ht hp
  · obtain ⟨v, hvt, hv⟩ := hF.exists_lt
    have hvnot : ¬ 0 < v := by linarith
    have hdomain : CandidatePowerDefined v (env "m") := by
      simpa [powerBody, DefinedCandidate, evalCandidate, Function.update] using hv
    rcases hdomain with hpos | ⟨n, hn, _⟩
    · exact (hvnot hpos).elim
    · exact candidate_power_primitive_integer env t n hn hp hF

/-- The full candidate statement with the published rule's original conditions. -/
theorem candidate_published_power (env : String → ℝ) (t : ℝ)
    (hc : ∀ c ∈ Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.conditions, c.Holds FieldInterpretation.real env)
    (hF : ∀ᶠ v in 𝓝 t, DefinedCandidate (Function.update env Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.x v)
      Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.body) :
    (∀ᶠ v in 𝓝 t, DefinedCandidate (Function.update env Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.x v)
      Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result) ∧
    HasDerivAt (fun v => evalCandidate (Function.update env Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.x v)
      Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result)
      (evalCandidate (Function.update env Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.x t) Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm.body) t := by
  have hp : env "m" ≠ -1 := by
    simpa [Rubi.rubi01_01_01_01Version4_16Rule002XPowerClosedForm, Condition.Holds, Defined, eval] using hc
  exact candidate_power_full env t hp hF

end OSRTest.RealPowerPrimitive
