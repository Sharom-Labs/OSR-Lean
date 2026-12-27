module

import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 1.2.1.2: the name of the list of RUBI rules that its rules come from. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def Section01_02_01_02.rubiSourceSection : String := "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p"

end

end OSR.Rubi
