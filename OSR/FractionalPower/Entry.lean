module

public import OSR.Core.FractionalEntry
public import OSR.Calculus

@[expose] public section

/-!
# Fractional powers: the record type

A record of the extension `fractional_powers/1` names an Integration rule and the theorems
that prove or refute it under the extension.  The records themselves are listed in
`OSR/FractionalPower/Catalog.lean` and in the modules of `OSR/Records/`; the exporter collects
them in `OSR.Catalogue.fractional`.  The type itself is in `OSR.Core.FractionalEntry`.
-/
