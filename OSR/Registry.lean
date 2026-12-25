module

public import OSR.Core.Registry
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Data.String.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Tauto
public import Lean.Data.Json.Basic

@[expose] public section

/-!
# OpenMath semantic registry

The registry is the single place where an OpenMath symbol identity is related
to a Lean interpretation.  It deliberately separates three things:

1. **identity** — the OpenMath symbol (`cd`, `name`) that a rule refers to;
2. **interpretation** — the Lean constant that represents the symbol in a
   given mathematical domain;
3. **justification** — why that interpretation is faithful, at which
   assurance level, and under which definedness restriction.

Lean constants are referenced with double-backtick names, so a misspelt or
nonexistent Mathlib declaration is a compile error rather than a silent
fabrication.  OpenMath symbols are never inferred from Lean names.
-/
