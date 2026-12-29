"""Historical imports used by the original command and maintainer tools."""

from rubi_state.bindings import (NUMBER_BINDERS, X_BINDERS, atoms, find_funcs, flatten_locals,
                                 linear_variables, pattern_atoms, strip_binders, subst_pattern,
                                 tied_variables)
from rubi_state.binomial_power_cuts import BINOMIAL_POWER_CUTS
from rubi_state.boolean_tests import (ALIASES, LITERALS, NEGATE, CondState, cnf, contains_head,
                                      count_symbol, is_heuristic, reduced)
from rubi_state.branch_cuts import BRANCH_CUTS
from rubi_state.check import (LEFT_OUT, check_left_out, left_out_differences, proved_over_reals,
                              stated_left_out, variants_without_row)
from rubi_state.condition_terms import (_inverse, _poly_mul, check_polynomials, check_total,
                                        clause_conds, identity_conds, literal, natural_test,
                                        poly_coeffs, polynomial, total)
from rubi_state.config import (GENERATOR, LAYOUT, MAX_CLAUSES, MAX_REDUCED, NOT_MIGRATED,
                               PRIORITY_BASE, RELEASE, Unsupported)
from rubi_state.convert_terms import (_v1_view, conv, conv_v2, derivative, heads_of, is_successor,
                                      is_three_f_two)
from rubi_state.cut_terms import (UNKNOWN_FACTORS, _ABX, _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE,
                                  _ARCTAN_BODY, _ARCTAN_CUT, _ARCTAN_LN_CUT, _ARCTAN_RESULT, _CDEX,
                                  _CDX, _CONJUGATE_BODY, _CUBIC, _CX, _CXN, _CX_INVERSE,
                                  _C_RATIO_POWER, _C_SPLIT_POWERS, _FGX, _FIXED_POWER, _F_POWER,
                                  _GHX, _INNER_JUMPS, _INTEGRAND_JUMPS, _JUMPS, _JUMPS_ARCTAN,
                                  _JUMPS_ARCTAN_U, _JUMPS_BY_PI, _JUMPS_RATIO, _JUMPS_SEGMENT,
                                  _JUMPS_U, _LN_ARCTAN_BODY, _LN_BINOMIAL, _LN_BODY, _LN_CUT,
                                  _LN_JUMP, _LN_JUMPS, _LN_LINEAR, _LN_LINEAR_2, _LN_LINEAR_3,
                                  _LN_OF_INVERSE, _LN_PRODUCT, _LN_RATIO, _LN_ROOT, _LN_SQUARE,
                                  _LN_TWO_POWERS, _LN_X, _LN_X_CUT, _LN_X_ONLY, _LN_X_ZERO,
                                  _LOG_ARGUMENT, _LOG_OF_POWER, _LOG_RESULT, _NO_POWER, _NO_ROOT,
                                  _NO_VALUE, _ONE_LOG_JUMPS, _OVER_ROOT, _QUADRATIC_RATIO,
                                  _RATIO_SEGMENT, _REAL_SEGMENT, _ROOT_SEGMENT, _SEVEN_LOGS,
                                  _SEVEN_LOGS_WHY, _SHIFTED, _SHIFTED_JUMP, _SHIFTED_POWER,
                                  _SHIFTED_WHY, _SHIFT_JUMPS, _SQUARE, _SQUARE_INVERSE, _TAKEN_OUT,
                                  _TWO_FACTORS, _TWO_LINEAR, _W1, _W2, _W_2F1, _W_EI, _W_EXPEI,
                                  _W_GAMMA, _W_LINEAR, _W_LINEAR_NEG, _W_LN, _W_LN_PARTS,
                                  _W_LN_PARTS_X, _W_NESTED_NEG, _W_NO_VALUE, _W_POWER,
                                  _W_POWER_NEG, _W_RATIO_POWER, _W_ROOT_FACTOR, _W_SPLIT_LOG,
                                  _W_SPLIT_POWERS, _W_SQUARE, _Y_ABX, _Y_CDX, _Y_FGX, _3_1, _3_2,
                                  _3_2_1, _3_2_2, _3_2_3, _3_3, _3_4, _3_5, _513, _516, _532, _533,
                                  _534, _537, _551, _5_3, _751, _7_3)
from rubi_state.elliptic_cuts import (ELLIPTIC_CUTS, OUR_ELLIPTIC_PI, RADICAL_CUTS, _ABSIN, _ABX2,
                                      _CDX2, _COT, _CSC, _CSC_CX, _DEFGHI, _EFX2, _OUR_PI, _PI,
                                      _PI_AXIS, _PI_KEPT, _PI_ROOTS, _SINE, _1112, _1129, _1131,
                                      _1135, _1137, _1213, _1223, _1227, _4121, _4123, _4511,
                                      _4521, _4522, _cubic, _lin, _over, _pi_quadratic,
                                      _pi_quartic, _pi_two, _signed)
from rubi_state.excluded_points import (EXCLUDED_POINTS, _ALGEBRAIC, _ARGUMENT, _A_MINUS_B_X,
                                        _BY_PARTS_LINEAR, _D_MINUS_E_X, _INVERSE_VARIABLE,
                                        _LOGARITHM, _MISCELLANEOUS, _NEW_DENOMINATOR, _QUOTIENT,
                                        _ROOT_BINOMIAL, _ROOT_TRINOMIAL, _TRINOMIAL, _by_parts,
                                        _double_zeros, _half_angles, _new_denominators,
                                        _rewritten_sums, _root_ratios, _split_roots, _tangents,
                                        _unknown_functions)
from rubi_state.expressions import (_uses_fn, children, closed_value, cond_exprs, cond_vars,
                                    exponent_vars, expr_heads, expr_ops, expr_vars, fn_at,
                                    fractional_exponents, subterms)
from rubi_state.findings import (COND_FINDING, HEURISTIC_FINDING, REC_FINDING, STATED2_NOTE,
                                 V2_NOTE, findings, findings_v2, tied_findings)
from rubi_state.generate import (generate, print_report, render_all, rewriting_program,
                                 undecided_reason, unsupported_reason)
from rubi_state.inverse_hyperbolic_cuts import INVERSE_HYPERBOLIC_CUTS
from rubi_state.inverse_trig_cuts import INVERSE_TRIG_CUTS, _ARCTAN_BODIES
from rubi_state.lean_files import (NOT_MIGRATED_HEADER, PROOFS_HEADER, STATED_HEADER, UNIT,
                                   file_name, layout_row, new_units, render_rule, rule_imports,
                                   stated_text)
from rubi_state.lean_terms import (and_list, expr_text, ff, lean_args, lean_cond, lean_expr,
                                   lean_str, omsym, open_math)
from rubi_state.log_cuts import LOG_CUTS, _LN_ARCTAN_BODIES, _LN_BODIES, _LOG_RESULT_CUTS
from rubi_state.normalized_power_cuts import NORMALIZED_POWER_CUTS
from rubi_state.plan import (Row, build_rows, load_layout, load_tsv_index, module_suffix, plan,
                             plan_names, section_digits)
from rubi_state.power_cuts import SINGLE_POWER_CUTS
from rubi_state.quadratic_cuts import QUADRATIC_POWER_CUTS
from rubi_state.range_data import MARKER, NO_SAMPLE, RANGES, RANGES_PATH, REAL_EMPTY, load_ranges
from rubi_state.range_files import legacy_id, ranged_files, stated_rule, update_heads, with_heads
from rubi_state.range_notes import ONLY_CHOOSE, OUTCOMES, added_notes, check_added, range_notes
from rubi_state.read_rules import (NUMBER_TEST, case_condition, domain_terms, exclude_points,
                                   function_names, leave_out_cuts, pred_heads, ranged_rule,
                                   translate_readings, translate_rule, translate_shapes, two_sides,
                                   without_conditions, without_repeats)
from rubi_state.rule_translation import check_rational, translate
from rubi_state.symbols import (EARLIER_RULES, EVALUATED_FIRST, EXPANSIONS, FORM_TESTS, GUARDS,
                                HEADS, HEURISTIC, IDENTITY_HELPERS, INTEGRABILITY, OP1, OPTIONS,
                                POINT_ARITY, POINT_HEADS, POLY_TESTS, PROGRAMS, RECIPROCAL_INVERSE,
                                SPECIAL_FUNCTIONS, UNSUPPORTED_WHY)
from rubi_state.terms import (NUMERIC_PREDICATES, Ctx, _add, _mul, chain, is_pattern_atom, is_x,
                              subst_expr, subst_term, vname)

__all__ = [name for name in globals() if not name.startswith("__")]
