import OSR.Generated.All
import OSRExport.Request

/-!
# Export and audit

Run with `just export`: `scripts/export.py` finds out which parts of the export have to be written, replaces the
first line by the modules they need, and sets

* `OSR_OUT_DIR` — the folder with `request`, the parts to write (`OSRExport/Request.lean`); they go there as well;
* `OSR_SOURCE_DIGEST` — what to write as the digest of the sources: a mark that `scripts/export_parts.py` replaces
  when it puts the parts together.

For every rule the audit checks, in the elaborated environment:

1. the rule declaration evaluates to the catalogue's rule value (the Integration rules have no catalogue: to a rule
   with the identifier of the layout's row);
2. the rule is well formed and uses only registered OpenMath symbols and declared heads;
3. each listed or found proof is a theorem whose type is *exactly* the statement for the rule and the domain;
4. each proof depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

The termination theorems of the profiles are checked in the same way.  Any violation is an error and the export
fails.  Kernel checking itself happened when the modules were compiled; `just check` additionally replays the
modules with `leanchecker`.

The code is in the `OSRExport` library.  Here is what evaluates declarations, which is `unsafe`.
-/

open Lean Meta

unsafe def evalRule (decl : Name) : MetaM OSR.Rule :=
  evalExpr OSR.Rule (mkConst ``OSR.Rule) (mkConst decl)

unsafe def evalBRule (decl : Name) : MetaM OSR.Logic.BooleanRule :=
  evalExpr OSR.Logic.BooleanRule (mkConst ``OSR.Logic.BooleanRule) (mkConst decl)

unsafe def runExport : MetaM Unit :=
  OSRExport.runRequest evalRule evalBRule OSRExport.Discovery.evalCRule OSRExport.Discovery.discoverRow

#eval runExport
