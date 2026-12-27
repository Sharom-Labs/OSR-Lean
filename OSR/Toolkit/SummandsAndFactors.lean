module

public import OSR.LinearCombinationOfIntegrals -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section
noncomputable section

/-! # The summands and factors of an expression. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def leftSummandOrSelf : Expr → Expr
  | .app2 .add E _ => E
  | E => E

def leftFactorOfRightSummandOrOne : Expr → Expr
  | .app2 .add _ (.app2 .mul K _) => K
  | _ => .int 1

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def leftFactorOrSelf : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR

def leftSummandOrSelfOfSum : Expr → Expr
  | .app2 .add a _ => a
  | e => e

def leftFactorOfLastSummandOrOne : Expr → Expr
  | .app2 .add _ (.app2 .mul k _) => k
  | _ => .int 1

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def leftFactorOfFirstSummand : Expr → Expr
  | .app2 .add (.app2 .mul k _) _ => k
  | e => e

def leftFactorOfSecondSummand : Expr → Expr
  | .app2 .add _ (.app2 .mul k _) => k
  | e => e

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

def leftFactorOrOne : Expr → Expr
  | .app2 .mul k _ => k
  | _ => .int 1

end

end OSR.Toolkit
