module

public import OSR.Toolkit.ArccoshOfFunction

@[expose] public section
noncomputable section

/-! # The real arccosh derivative chart

If the strict chart of `u` is open, nonconstancy makes it meet every source interval even
if `u` is not differentiable at the endpoint. The derivative itself is used only on the
strict chart. The original full differentiability condition is still an alternative. -/

namespace OSR.Rubi
open OSR.FractionalPower OSR.Calculus OSR.Toolkit Filter Topology

def arccoshChartOf (g : Expr) : Expr := undefinedOnBranchCutsOf g [innerUMinusOne]

def arccoshGuardedU (g : Expr) : Expr := .app2 .add innerU (.app2 .mul (.int 0) g)

def arccoshPredicate (s : OpenMathSymbol) (f : Expr) : Condition := .pred s "x" (.args [f]) (.args [])

def arccoshDiffOn (g : Expr) : Condition := arccoshPredicate ⟨"osr1", "differentiable"⟩ (arccoshGuardedU g)

def arccoshNonconstantOn (g : Expr) : Condition := arccoshPredicate Heads.nonconstantSymbol (arccoshGuardedU g)

def openArccoshChart : Condition := arccoshPredicate ⟨"osr1", "open_domain"⟩ (arccoshChartOf (.app1 .arccosh innerU))

/-- Preserve the old route or ask for differentiability on the open strict chart only. -/
def arccoshChartConditions (g F : Expr) : List Condition :=
  [.or (arccoshDiffOn g) openArccoshChart, .or (arccoshDiffOn g) (arccoshDiffOn (arccoshChartOf F)), arccoshNonconstantOn g]

local notation "realI" => FieldInterpretation.real.withHeadInterpretation

local notation "realP" => PowerExtension.realWithHeads

private def readFunction (E : HeadInterpretation ℝ) (env : String → ℝ) (f : Expr) : PartialFunction ℝ :=
  ⟨fun v => evalWithPowers (realI E) (realP E) (Function.update env "x" v) f,
    fun v => DefinedWithPowers (realI E) (realP E) (Function.update env "x" v) f⟩

private theorem read_pred {E : HeadInterpretation ℝ} {env : String → ℝ} {s : OpenMathSymbol} {f : Expr}
    (h : ConditionHoldsWithPowers (realI E) (realP E) env (arccoshPredicate s f)) :
    E.pred s [readFunction E env f] [] := h.2.2

private theorem arccoshGuardedU_dom {E : HeadInterpretation ℝ} {env : String → ℝ} {g : Expr} {v : ℝ} :
    (readFunction E env (arccoshGuardedU g)).dom v ↔ E.fnDefined "u" [v] ∧ (readFunction E env g).dom v := by
  simp [readFunction, arccoshGuardedU, innerU, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation]

private theorem arccoshGuardedU_val {E : HeadInterpretation ℝ} {env : String → ℝ} {g : Expr} :
    (readFunction E env (arccoshGuardedU g)).val = fun v => E.fn "u" [v] := by
  funext v
  simp [readFunction, arccoshGuardedU, innerU, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation]

private theorem arccoshChartOf_dom {E : HeadInterpretation ℝ} {env : String → ℝ} {g : Expr} {v : ℝ} :
    (readFunction E env (arccoshChartOf g)).dom v ↔
      (readFunction E env g).dom v ∧ E.fnDefined "u" [v] ∧ 1 < E.fn "u" [v] := by
  change DefinedWithPowers (realI E) (realP E) (Function.update env "x" v) (undefinedOnBranchCutsOf g [innerUMinusOne]) ↔ _
  rw [definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [readFunction, innerUMinusOne, innerU, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, add_comm (-1 : ℝ), ← sub_eq_add_neg, sub_pos]

/-- Local differentiability on the chart, under either the original or restricted condition. -/
theorem arccosh_chart_differentiable {E : HeadInterpretation ℝ} {g F : Expr} {env : String → ℝ} {t : ℝ}
    (dd : DifferentiableHeadHasItsMeaning (realI E))
    (hc : ∀ c ∈ arccoshChartConditions g F, ConditionHoldsWithPowers (realI E) (realP E) env c)
    (hg : ∀ᶠ v in 𝓝 t, DefinedWithPowers (realI E) (realP E) (Function.update env "x" v) g)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (realI E) (realP E) (Function.update env "x" v) F)
    (hu : ∀ᶠ v in 𝓝 t, E.fnDefined "u" [v] ∧ 1 < E.fn "u" [v]) :
    DifferentiableAt ℝ (fun v => E.fn "u" [v]) t := by
  rcases hc _ (by simp [arccoshChartConditions] : .or (arccoshDiffOn g) (arccoshDiffOn (arccoshChartOf F)) ∈ arccoshChartConditions g F) with hd | hd
  · rw [← arccoshGuardedU_val (E := E) (env := env) (g := g)]
    exact (dd _).mp (read_pred hd) t ((hg.and hu).mono fun _ ⟨hg, hu, _⟩ => arccoshGuardedU_dom.mpr ⟨hu, hg⟩)
  · rw [← arccoshGuardedU_val (E := E) (env := env) (g := arccoshChartOf F)]
    exact (dd _).mp (read_pred hd) t ((hF.and hu).mono fun _ ⟨hF, hu, hp⟩ => arccoshGuardedU_dom.mpr ⟨hu, arccoshChartOf_dom.mpr ⟨hF, hu, hp⟩⟩)

/-- A common thinness argument for the four written reductions. -/
theorem arccosh_chart_thin {E : HeadInterpretation ℝ} {F g : Expr} {cs : List Condition}
    (hF : containsSubterm (.app1 .arccosh innerU) F = true)
    (dd : DifferentiableHeadHasItsMeaning (realI E)) (dn : NonconstantHeadHasItsMeaning (realI E))
    (op : OpenDomainHeadHasItsMeaning (realI E))
    (hg : ∀ env v, DefinedWithPowers (realI E) (realP E) (Function.update env "x" v) F →
      DefinedWithPowers (realI E) (realP E) (Function.update env "x" v) g)
    (hcs : ∀ c ∈ arccoshChartConditions g F, c ∈ cs) :
    BranchCutsAreThin (realI E) (realP E) "x" cs F [innerUMinusOne] := by
  intro env hc t ht
  have H := ht.mono fun v h => innerU_defined_of_arccosh_innerU_defined ((definedWithPowers_of_containsSubterm F hF).1 h)
  have hu : ∀ᶠ v in 𝓝 t, E.fnDefined "u" [v] ∧ 1 ≤ E.fn "u" [v] := H
  have domain := (ht.and hu).mono fun v ⟨h, hu, _⟩ => (arccoshGuardedU_dom (g := g) (env := env)).mpr ⟨hu, hg env v h⟩
  have hn := (dn _).mp (read_pred (hc _ (hcs _ (by simp [arccoshChartConditions] : arccoshNonconstantOn g ∈ arccoshChartConditions g F)))) t domain
  rw [arccoshGuardedU_val] at hn
  have hout : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, 1 < E.fn "u" [v] := by
    rcases hc _ (hcs _ (by simp [arccoshChartConditions] : .or (arccoshDiffOn g) openArccoshChart ∈ arccoshChartConditions g F)) with hd | ho
    · have D := (eventually_eventually_nhds.2 domain).mono fun v hv => (dd _).mp (read_pred hd) v hv
      rw [arccoshGuardedU_val] at D
      exact frequently_lt (D.mono fun _ h => h.continuousAt) (hu.mono fun _ h => h.2) hn
    · have visits : ∃ᶠ s in 𝓝 t, 1 < E.fn "u" [s] := by
        by_contra h
        have eq : ∀ᶠ v in 𝓝 t, E.fn "u" [v] = 1 := ((not_frequently.mp h).and hu).mono fun _ h => le_antisymm (le_of_not_gt h.1) h.2.2
        exact hn (eq.mono fun _ h => h.trans eq.self_of_nhds.symm)
      refine (visits.and_eventually H).mono fun v ⟨hv, h⟩ => ?_
      have hdom : (readFunction E env (arccoshChartOf (.app1 .arccosh innerU))).dom v :=
        arccoshChartOf_dom.mpr ⟨(by simpa [readFunction, innerU, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using h), h.1, hv⟩
      exact (op _ (read_pred ho) v hdom).mono fun _ h => (arccoshChartOf_dom.mp h).2.2
  exact ((hout.and_eventually (eventually_eventually_nhds.2 (ht.and hu)))).mono fun _ h =>
    (h.1.and h.2).mono fun _ ⟨h, hF, hu, _⟩ => arccoshChartOf_dom.mpr ⟨hF, hu, h⟩

end OSR.Rubi
