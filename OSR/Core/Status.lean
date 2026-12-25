module

public import OSR.Core.Registry

@[expose] public section

/-!
# Proof status and build information in the export
-/

namespace OSR.Export

open OSR

/-- Version of the interchange format produced by this exporter. -/
def formatVersion : String := "1.0.0-alpha.1"

/-- Proof status of a rule in a domain. -/
inductive Status where
  | proved
  | unproved
  | counterexample
  | unsupported
  | generationError
  deriving DecidableEq, Repr, BEq

/-- The status of a domain without proof or counterexample: unproved when the entry marks it
unproved or when the registry interprets every symbol of the rule there (assurance other than
unsupported), unsupported otherwise. -/
def statusWithoutProof (unproved : Bool) (a : Assurance) : Status :=
  if unproved || a != .unsupported then .unproved else .unsupported

/-- Stable key of a status. -/
def Status.key : Status → String
  | .proved => "proved"
  | .unproved => "unproved"
  | .counterexample => "counterexample"
  | .unsupported => "unsupported"
  | .generationError => "generation_error"

/-- Verification facts for one rule in one domain. -/
structure Verification where
  domain : Domain
  status : Status
  theoremName : Option Lean.Name
  /-- The checked statement, e.g. `OSR.Rule.Holds OSR.Trigonometry.pythagorean OSR.Domain.real`. -/
  statement : Option String
  axioms : List Lean.Name
  mappingAssurance : Assurance
  /-- Proved, standard axioms only, and certifiable mapping assurance. -/
  certified : Bool
  deriving Repr

/-- Build-wide reproducibility information. -/
structure BuildInfo where
  leanToolchain : String
  mathlibRevision : String
  /-- SHA-256 over the sorted list of `sha256  path` lines of the Lean sources,
  `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. -/
  sourceDigest : String
  deriving Repr

end OSR.Export
