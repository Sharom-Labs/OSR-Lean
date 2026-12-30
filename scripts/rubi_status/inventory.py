"""Combine the export and both Rubi lists into the dashboard data."""

from __future__ import annotations

import collections
import sys
import json
import statement_content
from extra_conditions import extra_text
from remembered import digest

from .codes import (CONTRIBUTING_URL, DOMAINS, INTEGER_ONLY, KINDS, LABELS, ORDER, RANK, REPO_URL,
                    ROOT, chapter_of, parse_legacy, section_key, split_section)
from .exponents import exponent_class
from .record_status import (branch_cuts, check_examined, content_status, counted_in,
                            excluded_points, extension_name, first_finding, load_no_instance,
                            load_ranges, load_reasons, load_special_cases, load_special_points,
                            on_part_of_domain, only_with, record_status, uses_symbol, variant_only)

# Where the class of a rule's exponents is kept (`remembered.Memory`); `state_rubi_rules.py --check` sets it.
memory = None


def class_of(rule: dict) -> str:
    if memory is None:
        return exponent_class(rule)
    return memory.get(("exponents", digest(json.dumps([rule.get(k) for k in ("pattern", "replacement", "conditions")]))),
                      lambda: exponent_class(rule))


def build(export: dict, report: dict, rules: list, release_rules: list, issue_map: dict, commit: str,
          extensions: list | None = None):
    # Every rule of both lists is a node addressed by a locator (kind, path, n):
    # "r" for the release, "o" for a rule of the list from Rubi 4.16.1, "l" for
    # a later rule of the list, numbered by the list.
    locs: list[tuple[str, str, int]] = []
    node_forms, node_facts = [], []
    by_key = {False: {}, True: {}}  # from the release? -> (path, n) -> node
    for is_release, items in ((False, rules), (True, release_rules)):
        for path, n, version, forms, facts in items:
            kind = "r" if is_release else ("o" if version == "4.16.1" else "l")
            by_key[is_release][(path, n)] = len(locs)
            locs.append((kind, path, n))
            node_forms.append(forms)
            node_facts.append(facts)

    # Nodes with equal canonical forms (exact, or after renaming pattern
    # variables) state the same rule.
    parent = list(range(len(locs)))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    seen: dict[str, int] = {}
    for i, forms in enumerate(node_forms):
        for form in forms:
            if form in seen:
                a, b = find(i), find(seen[form])
                if a != b:
                    parent[max(a, b)] = min(a, b)
            else:
                seen[form] = i

    # Records and not-migrated report entries, by node.
    recs_of = collections.defaultdict(list)
    unknown = []
    exponent_classes = {"R": collections.Counter(), "C": collections.Counter()}
    special, no_instance = load_special_points(), load_no_instance()
    no_common = load_reasons(ROOT / "data" / "no-common-domain.tsv")
    ranges = load_ranges()
    special_cases = {(i.removeprefix("integration."), d): case for (i, d), case in load_special_cases().items()}
    by_id = {rule["id"]: rule for rule in export["rules"]}
    coverage = collections.defaultdict(dict)
    for cert in report.get("variant_coverage", []):
        coverage[cert["id"].removeprefix("integration.")][DOMAINS[cert["domain"]]] = cert
    exact_proofs = collections.defaultdict(dict)
    for cert in report.get("exact_condition_ranges", []):
        exact_proofs[cert["id"].removeprefix("integration.")][DOMAINS[cert["domain"]]] = cert
    extra = {(i.removeprefix("integration."), d): x for i, rule in by_id.items() for d in "RC"
             if (x := extra_text(rule, by_id, d))}
    for rule in export["rules"]:
        parsed = parse_legacy(rule.get("legacy_id"))
        node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
        if node is None:
            unknown.append(f"{rule['id']} ({rule.get('legacy_id')})")
            continue
        st = {DOMAINS[v["domain"]]: v for v in rule["verification"]}
        cls = class_of(rule)
        status = {}
        for d in "RC":
            status[d] = record_status(st[d])
            if status[d] == "x" and ((rule["id"], st[d]["domain"]) in no_instance | no_common.keys() or (d == "R" and any(
                    uses_symbol(rule.get(k), "nums1", "i") for k in ("pattern", "replacement", "conditions")))):
                status[d] = "na"
            if d == "C" and status[d] == "r" and (rule["id"], "v1") in special:
                status[d] = "b"
            if status[d] in INTEGER_ONLY:
                exponent_classes[d][cls] += 1
                if cls == "free":
                    status[d] = INTEGER_ONLY[status[d]]
        status["R"] = on_part_of_domain(rule, status["R"])
        check_examined(rule, status)
        recs_of[node].append({
            "id": rule["id"].removeprefix("integration."),
            "R": content_status(rule, node_facts[node], status["R"]),
            "C": content_status(rule, node_facts[node], status["C"]),
            "tR": st["R"].get("theorem", ""),
            "tC": st["C"].get("theorem", ""),
            "f": first_finding(rule),
        })
        if constant := statement_content.constant_functions(rule, node_facts[node]):
            recs_of[node][-1]["cu"] = constant
        if why := {d: x for d in "RC" if (x := no_common.get((rule["id"], st[d]["domain"])))}:
            recs_of[node][-1]["nc"] = why
        if where := excluded_points(rule):
            recs_of[node][-1]["w"] = where
        if rule["id"] in ranges:
            recs_of[node][-1]["g"] = ranges[rule["id"]]
        if cut := branch_cuts(rule, status):
            recs_of[node][-1]["w"] = ", and ".join(filter(None, [recs_of[node][-1].get("w"), cut]))
    # Extension records: proofs of v1 catalogue rules under the non-integer
    # power extension, which covers every exponent.
    ext_names = []
    for data in extensions or []:
        name = extension_name(data)
        ext_names.append(name)
        for rule in data["records"]:
            parsed = parse_legacy(rule.get("legacy_id"))
            node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
            if node is None:
                unknown.append(f"{name}: {rule['id']} ({rule.get('legacy_id')})")
                continue
            rec = {"id": rule["id"].removeprefix("integration."), "ext": name}
            for v in rule["verification"]:
                d = DOMAINS[v["domain"]]
                st = record_status(v)
                if d == "C" and st == "r" and (rule["id"], name) in special:
                    st = "b"
                rec[d] = st
                rec["t" + d] = v.get("theorem", "")
            stated = by_id.get(rule["id"], rule)
            if "R" in rec:
                rec["R"] = on_part_of_domain(stated, rec["R"])
            check_examined(stated, rec)
            for d in "RC":
                if d in rec:
                    rec[d] = content_status(stated, node_facts[node], rec[d])
            if constant := statement_content.constant_functions(stated, node_facts[node]):
                rec["cu"] = constant
            recs_of[node].append(rec)
    why_of = {}
    for x in report["not_migrated"]:
        parsed = parse_legacy(x["legacy_id"])
        node = by_key[parsed[2]].get(parsed[:2]) if parsed else None
        if node is None:
            unknown.append(f"not migrated: {x['legacy_id']}")
            continue
        if not why_of.get(node, "").startswith("unsupported"):
            why_of[node] = " ".join(x["reason"].split())
    if unknown:
        sys.exit("legacy ids not in data/rubi-rules.tsv or data/rubi-release-rules.tsv:\n  "
                 + "\n  ".join(unknown[:20]))

    # One row per distinct rule of either list. Its home is its release
    # locator where the release has it, else its 4.16.1 locator, else its
    # list locator.
    members = collections.defaultdict(list)
    for i in range(len(locs)):
        members[find(i)].append(i)
    kind_rank = {"r": 0, "o": 1, "l": 2}

    def loc_key(i):
        kind, path, n = locs[i]
        return kind_rank[kind], chapter_of(path)[0], section_key(path), n

    rows = []
    merge = collections.Counter()
    for group in members.values():
        listed = [i for i in group if locs[i][0] != "r"]
        group = sorted(group, key=loc_key)
        row = {"locs": [locs[i] for i in group], "recs": [r for i in group for r in recs_of.get(i, [])]}
        whys = [why_of[i] for i in group if i in why_of]
        row["recs"].sort(key=lambda r: (r["id"], r.get("ext", "")))
        for r in row["recs"]:
            in_domains = [d for d in "RC" if (r["id"], d) in special_cases]
            if len(in_domains) == 2:
                r["xc"] = special_cases[r["id"], "R"]
            elif in_domains:
                r["xd"] = in_domains[0]
        # A variant for a special case does not settle the rule.
        counted = [r for r in row["recs"] if "xc" not in r]
        in_domain = {d: counted_in(counted, d) for d in "RC"}
        if counted:
            for d, counted in in_domain.items():
                row[d] = max((r[d] for r in counted if d in r), key=RANK.__getitem__)
                if any(r.get("ext") and r.get(d) in ("p", "pv", "pd", "cu") for r in counted):
                    row["x" + d] = 1
                if any(r.get("ext") and r.get(d) == "r" for r in counted):
                    row["xr" + d] = 1
                    if row[d] in ("u", "b"):
                        row[d] = "r"
                elif any(r.get("ext") and r.get(d) == "b" for r in counted) and row[d] == "u":
                    row[d] = "b"
                if row[d] in ("p", "pv") and variant_only(counted, extra, d):
                    # The proof off the cut covers more parameters, but must not hide what the other one needs.
                    in_domain[d] = [r for r in counted if r.get(d) != "pd"]
                if row[d] in ("i", "iv") and all("cu" in r for r in counted if r.get(d) == row[d]):
                    row[d] = "cu"
            row["g"] = {d: found for d in "RC" if row[d] in ("p", "pv") and (
                found := min((r["g"][d] for r in in_domain[d] if d in r.get("g", {})), default=""))}
            # Every proof asks for more than RUBI's rule does: it is of a variant with a further condition,
            # or the statement itself has a condition that does not follow from RUBI's tests.
            row["e"] = {}
            for d in "RC":
                if row[d] in ("p", "pv", "pd", "cu") and (conditions := only_with(in_domain[d], extra, d)):
                    row["e"][d] = conditions
            exact = {d: cert for rec in counted for d, cert in exact_proofs[rec["id"]].items()}
            if exact:
                row["exact_proofs"] = exact
            cases = {d: cert for rec in counted for d, cert in coverage[rec["id"]].items()}
            if cases:
                row["cases"] = cases
                for d in cases:
                    row[d] = "p"
                    row["e"].pop(d, None)
                    row["g"].pop(d, None)
        elif whys:
            # A rule listed as unsupported (it uses a symbol or construct OSR has
            # no semantics for) is "unsupported"; the others need non-integer powers.
            unsup = [w for w in whys if w.startswith("unsupported")]
            # One whose reason starts "not applicable" is a procedure with nothing to prove.
            na = [w for w in whys if w.startswith("not applicable")]
            row["R"] = row["C"] = "x" if unsup else "na" if na else "nm"
            row["why"] = (unsup or na or whys)[0]
        else:
            row["R"] = row["C"] = "ns"
        rows.append(row)
        merge["home_" + locs[group[0]][0]] += 1
        if not listed:
            merge["release_only"] += 1
        merge["release_stated"] += sum(1 for i in group if locs[i][0] == "r" and i in recs_of)
        # RUBI's rule claims nothing, whatever its statement and proofs are.
        if all(node_facts[i]["no_answer"] for i in group):
            row["R"] = row["C"] = "no"
    # Sections: every path a locator names, in chapter and numeric order.
    release_paths = {path for path, *_ in release_rules}
    paths = sorted({loc[1] for row in rows for loc in row["locs"]},
                   key=lambda p: (chapter_of(p)[0], section_key(p)))
    sec_index = {p: i for i, p in enumerate(paths)}
    rows.sort(key=lambda r: (sec_index[r["locs"][0][1]], kind_rank[r["locs"][0][0]], r["locs"][0][2]))
    chapters: dict[int, dict] = {}
    sections = []
    for p in paths:
        cnum, ctitle = chapter_of(p)
        num, title = split_section(p)
        sec = {"path": p, "num": num, "title": title, "ch": cnum}
        if p not in release_paths:
            sec["old"] = 1
        sections.append(sec)
        chapters.setdefault(cnum, {"num": cnum, "title": ctitle})

    def counts(items):
        c = {"total": 0, "R": collections.Counter(), "C": collections.Counter()}
        for r in items:
            c["total"] += 1
            for d in "RC":
                c[d][r[d]] += 1
        return {"total": c["total"], "R": {k: c["R"][k] for k in ORDER if c["R"][k]},
                "C": {k: c["C"][k] for k in ORDER if c["C"][k]}}

    main_rows = rows
    for s in sections:
        s["rubi"] = counts(r for r in main_rows if r["locs"][0][1] == s["path"])
    for c in chapters.values():
        c["rubi"] = counts(r for r in main_rows if chapter_of(r["locs"][0][1])[0] == c["num"])
        c["issue"] = issue_map.get(str(c["num"])) or (
            f"{REPO_URL}/issues?q=is%3Aissue+label%3Atracking+in%3Atitle+%22Chapter+{c['num']}%3A%22")

    build_info = export.get("build", {})
    meta = {
        "commit": commit,
        "lean_toolchain": build_info.get("lean_toolchain", ""),
        "mathlib_revision": build_info.get("mathlib_revision", ""),
        "source_digest": build_info.get("source_digest", ""),
        "records": len(export["rules"]),
        "not_migrated_listed": len(report["not_migrated"]),
        "list_rules": len(rules),
        "release_rules": len(release_rules),
        "rubi_rules": len(main_rows),
        "home_release": merge["home_r"],
        "home_416": merge["home_o"],
        "home_list": merge["home_l"],
        "release_only": merge["release_only"],
        "release_stated": merge["release_stated"],
        "labels": LABELS,
        "exponent_classes": {d: {k: exponent_classes[d][k] for k in ("literal", "forced", "free")} for d in "RC"},
        "extensions": ext_names,
        "extension_records": sum(len(d["records"]) for d in extensions or []),
        "extension_refuted": {d: sum(1 for r in main_rows if r.get("xr" + d)) for d in "RC"},
        "ranges": {d: {k: sum(1 for r in main_rows if r[d] in ("p", "pv") and r.get("g", {}).get(d, "") == k)
                       for k in ("exact", "sufficient", "")} for d in "RC"},
        "extra": {d: sum(1 for r in main_rows if r[d] in ("p", "pv") and d in r.get("e", {})) for d in "RC"},
        "kinds": KINDS,
        "order": ORDER,
        "rubi": counts(main_rows),
        "repo": REPO_URL,
        "contributing": CONTRIBUTING_URL,
        "tracking": REPO_URL + "/issues?q=label%3Atracking",
    }
    return {"meta": meta, "chapters": [chapters[k] for k in sorted(chapters)],
            "sections": sections, "rows": [compact(r, sec_index) for r in rows]}


def compact(row: dict, sec_index: dict) -> dict:
    kind, path, n = row["locs"][0]
    out = {"s": sec_index[path], "n": n, "R": row["R"], "C": row["C"]}
    if kind != "r":
        out["k"] = kind
    if len(row["locs"]) > 1:
        out["a"] = [[k, sec_index[p], m] for k, p, m in row["locs"][1:]]
    if row.get("why"):
        out["why"] = row["why"]
    if row["recs"]:
        out["recs"] = row["recs"]
    if row.get("g"):
        out["g"] = row["g"]
    if row.get("e"):
        out["e"] = row["e"]
    if row.get("cases"):
        out["cases"] = row["cases"]
    if row.get("exact_proofs"):
        out["exact_proofs"] = row["exact_proofs"]
    x = "".join(d for d in "RC" if row.get("x" + d))
    if x:
        out["x"] = x
    xr = "".join(d for d in "RC" if row.get("xr" + d))
    if xr:
        out["xr"] = xr
    return out
