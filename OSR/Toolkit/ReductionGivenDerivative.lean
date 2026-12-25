module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-!
# Reductions `A + C ∫ H dx` with given derivatives

For results whose derivative `derivE` does not compute: `A` contains a sum over coefficients or a remainder of
polynomials, read at `x`, or `C` contains `x` and has the derivative 0.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- **The result `A + C ∫ H dx`**, where the derivative `A'` of `A` is given and that of `C` is 0. -/
theorem Laws.reduction_given (L : Laws I P) {n : String} {cs : List Cond} {F A C H : Expr}
    (hn : n ≠ "x" ∧ holeFree [n] A = true ∧ holeFree [n] C = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜, Dom I P (Function.update env "x" t) F →
      ∃ A' : 𝕜, HasDerivAt (fun v => val I P (Function.update env "x" v) A) A' t ∧
        HasDerivAt (fun v => val I P (Function.update env "x" v) C) 0 t ∧
        (Dom I P (Function.update env "x" t) A ∧ Dom I P (Function.update env "x" t) C ∧
          Dom I P (Function.update env "x" t) H) ∧
        A' + val I P (Function.update env "x" t) C * val I P (Function.update env "x" t) H =
          val I P (Function.update env "x" t) F) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .add A (.app2 .mul C (.var n))) [(n, H)] := by
  obtain ⟨hx, hA, hC⟩ := hn
  intro env hc t hF
  have e : ∀ {B : Expr}, holeFree [n] B = true → ∀ v z,
      val I P (Function.update (fun k => if k = n then z else env k) "x" v) B =
        val I P (Function.update env "x" v) B ∧
      (Dom I P (Function.update (fun k => if k = n then z else env k) "x" v) B ↔
        Dom I P (Function.update env "x" v) B) := fun {B} hB v z => L.val_congr B fun m hm => by
    have : m ≠ n := by simpa using List.all_eq_true.1 hB m hm
    by_cases k : m = "x" <;> simp_all
  refine L.rec_one_at ?_
  filter_upwards [hF] with s hs
  obtain ⟨A', h1, h2, ⟨h3, h4, h5⟩, h6⟩ := h env (L.conds hc) s ((L.read _ _).2.1 hs)
  refine ⟨_, _, A', fun v z => ?_, h1, h2, h5, fun z => ⟨(e hA s z).2.2 h3, (e hC s z).2.2 h4, trivial⟩, h6⟩
  change val I P _ A + val I P _ C * _ = _
  rw [(e hA v z).1, (e hC v z).1]
  simp [val, Function.update_of_ne hx]

/-- The value of an expression without `x` is constant in `x`. -/
theorem Laws.constant (L : Laws I P) {C : Expr} (hC : constIn "x" [] C = true) (env : String → 𝕜) (t : 𝕜) :
    HasDerivAt (fun v => val I P (Function.update env "x" v) C) 0 t := by
  refine (hasDerivAt_const t (val I P env C)).congr_of_eventuallyEq (.of_forall fun v => ?_)
  refine (L.val_congr C fun m hm => ?_).1
  have : m ≠ "x" := by simpa [constIn] using List.all_eq_true.1 hC m hm
  simp [this]

end OSR.Toolkit
