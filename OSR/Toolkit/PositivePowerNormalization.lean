module

public import OSR.Toolkit.PositiveRadicalNormalization
import OSR.FractionalPower.PrincipalValues.Transfer

import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Normalize a real power without changing its branch

Divide its base by the positive magnitude of the intercept and extract the
corresponding positive constant power. Negative bases remain negative, so the
identity also includes signed integer powers. The original power, rather than
any newly introduced fractional power, determines the domain.
-/

namespace OSR.Toolkit.PositivePowerNormalization

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.PositiveRadicalNormalization Filter Topology

local notation "I" => FieldInterpretation.real
local notation "P" => PowerExtension.real
local notation "val" => evalWithPowers I P
local notation "ok" => DefinedWithPowers I P

private theorem power_scaled {env : String → ℝ} {a p : String} {F : Expr}
    (ha : env a ≠ 0) (h : ok env (.pow F (.var p))) :
    ok env (.pow (radicand a F) (.var p)) ∧ ok env (.pow (scale a) (.var p)) ∧
      0 < val env (.pow (scale a) (.var p)) ∧
      val env (.pow F (.var p)) =
        val env (.pow (scale a) (.var p)) * val env (.pow (radicand a F) (.var p)) := by
  have hp : 0 < |env a| := abs_pos.mpr ha
  have ds : ok env (scale a) := ⟨trivial, trivial⟩
  have de : val env (radicand a F) = val env F * |env a|⁻¹ := by
    simp [radicand, evalWithPowers, scale, FieldInterpretation.real, PowerExtension.real, Real.rpow_neg_one]
  have dn : ok env (radicand a F) := ⟨h.1, (inv_ok _ _).2 ⟨ds, hp.ne'⟩⟩
  have eq : |env a| * val env (radicand a F) = val env F := by
    rw [de, mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]
  have defined : PowerExtension.real.powDefined (val env F) (env p) :=
    h.2.2.resolve_left (fun h => by simp [Expr.closed] at h)
  have df : PowerExtension.real.powDefined (|env a| * val env (radicand a F)) (env p) := by
    rwa [eq]
  obtain ⟨hd, he, -⟩ := rpow_mul_pos_left hp df
  refine ⟨⟨dn, trivial, .inr hd⟩, ⟨ds, trivial, .inr (.inl hp)⟩,
    Real.rpow_pos_of_pos hp _, ?_⟩
  change val env F ^ env p = |env a| ^ env p * val env (radicand a F) ^ env p

  simpa only [eq] using he

/-- Replace only the chosen power in the residual and use the magnitude of the
intercept as the constant scale. The written selectors already require it to
be nonzero. There is no further sign or order test. -/
def normalized (r : CalculusRule) (cs : List Condition) (a p : String) (C : Context) (F : Expr) : CalculusRule :=
  {r with
    id := r.id ++ "PositivePowerScale"
    legacyId := none
    conditions := cs
    result := .app2 .mul (C.factor (.pow (scale a) (.var p))) (.var "I1")
    integrals := [("I1", C.fill (.pow (radicand a F) (.var p)))]
    excluded := []
    offCutReal := []
    offCutComplex := []}

/-- Each point of the original real domain is retained whenever the original
intercept selector holds. No assumptions on the other factors are needed. -/
theorem normalized_holds_real {r : CalculusRule} {cs : List Condition} {a p : String} {C : Context} {F : Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x") (ha : a ≠ "x" ∧ a ≠ "I1")
    (hp : p ≠ "x" ∧ p ≠ "I1") (hm : .ne (.var a) (.int 0) ∈ cs)
    (hF : r.body = C.fill (.pow F (.var p))) :
    (normalized r cs a p C F).HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real

  obtain ⟨hs, hx⟩ := hr
  simp only [CalculusRule.HoldsOffAllCuts, normalized, hs, hx, hF]
  have vars : (C.factor (.pow (scale a) (.var p))).varList = [a, p] := by
    simp [factor_vars, scale, Expr.varList]
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by simp [vars, ha.2.symm, hp.2.symm]) fun env hc t ht => ?_
  have hn : env a ≠ 0 := by simpa [evalWithPowers] using (hc _ hm).2.2
  have hnt : Function.update env "x" t a ≠ 0 := by simpa [Function.update_of_ne ha.1] using hn
  obtain ⟨dH, dK, hK, he⟩ := power_scaled hnt (C.defined_filler ht)
  obtain ⟨dk, -, dh, eq⟩ := C.scaled dH dK hK he ht
  refine ⟨dk, dh, eq, ?_⟩
  refine (hasDerivAt_const t (val env (C.factor (.pow (scale a) (.var p))))).congr_of_eventuallyEq (.of_forall fun v => ?_)
  apply evalWithPowers_congr
  intro n hn'
  rw [vars] at hn'
  rcases List.mem_cons.mp hn' with rfl | hn'
  · simp [ha.1]
  · obtain rfl := List.mem_singleton.mp hn'
    simp [hp.1]

end OSR.Toolkit.PositivePowerNormalization
