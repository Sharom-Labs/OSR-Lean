module

public import OSR.Core.Calculus

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus

/-- At zero affine tangent slope the source is constant on its domain. -/
def atZeroTangentSlope (r : CalculusRule) : CalculusRule :=
  { r with
    id := r.id ++ "AtZeroSlope"
    shape := .antideriv
    substs := []
    integrals := []
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") r.body }

end OSR.Toolkit
