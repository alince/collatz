"""
Unit tests for `collatz_analysis.cs_cegar_redteam` (Track 4: Adversarial 3x3
Counter-Model Falsifier & CEGAR Obstruction Verifier).
"""

from __future__ import annotations

import contextlib
import copy
import io
import math
import unittest
from fractions import Fraction
from functools import wraps
from pathlib import Path
from typing import Callable, Dict, Optional, Sequence, Tuple
from unittest import mock

def _shared_test_runtime_state() -> Dict[str, object]:
    import collatz_analysis as _ca_pkg
    import collatz_analysis.cli as _cli_mod
    import collatz_analysis.cs_cegar_redteam as _rt_mod
    import collatz_analysis.formal_proofs as _fp_mod

    state = getattr(_ca_pkg, "_SHARED_TEST_RUNTIME_CACHE", None)
    if state is None:
        cli_snap = tuple(
            (k, v)
            for k, v in _cli_mod.__dict__.items()
            if callable(v) and not k.startswith("__")
        )
        fp_snap = tuple(
            (k, v)
            for k, v in _fp_mod.__dict__.items()
            if callable(v) and not k.startswith("__")
        )
        wave_snap = tuple(
            (f"run_wave{idx}_whole_space_campaign", getattr(_rt_mod, f"run_wave{idx}_whole_space_campaign"))
            for idx in range(4, 21)
        )
        state = {
            "cli_dp50": None,
            "suite_report": None,
            "prewave_memo": {},
            "cli_snap": cli_snap,
            "fp_snap": fp_snap,
            "wave_snap": wave_snap,
        }
        setattr(_ca_pkg, "_SHARED_TEST_RUNTIME_CACHE", state)
    return state


def _is_full_suite_unmocked() -> bool:
    import collatz_analysis.cli as _cli_mod
    import collatz_analysis.cs_cegar_redteam as _rt_mod
    import collatz_analysis.formal_proofs as _fp_mod

    state = _shared_test_runtime_state()
    if not _fp_mod._is_lean_exec_unmocked() or not _rt_mod._are_redteam_callees_unpatched():
        return False
    for k, v in state["cli_snap"]:  # type: ignore[attr-defined]
        if _cli_mod.__dict__.get(k) is not v:
            return False
    for k, v in state["fp_snap"]:  # type: ignore[attr-defined]
        if _fp_mod.__dict__.get(k) is not v:
            return False
    for k, v in state["wave_snap"]:  # type: ignore[attr-defined]
        if _rt_mod.__dict__.get(k) is not v:
            return False
    return True


def _get_cached_cli_summary_dp50(
    cli_fn: Callable[[Optional[Sequence[str]]], int],
) -> Tuple[int, str]:
    from collatz_analysis.cli import main as _real_cli_main

    if cli_fn is not _real_cli_main or not _is_full_suite_unmocked():
        buf_custom = io.StringIO()
        with contextlib.redirect_stdout(buf_custom):
            rc_custom = cli_fn(["--summary", "--dp-depth", "50"])
        return rc_custom, buf_custom.getvalue()
    state = _shared_test_runtime_state()
    cached = state["cli_dp50"]
    if cached is None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_fn(["--summary", "--dp-depth", "50"])
        cached = (rc, buf.getvalue())
        if rc == 0 and _is_full_suite_unmocked():
            state["cli_dp50"] = cached
    return cached  # type: ignore[return-value]


def _get_cached_full_proof_suite_report(
    report_fn: Callable[[], Dict[str, object]],
) -> Dict[str, object]:
    from collatz_analysis.formal_proofs import (
        generate_full_proof_suite_report as _real_report_fn,
    )

    if report_fn is not _real_report_fn or not _is_full_suite_unmocked():
        return report_fn()
    state = _shared_test_runtime_state()
    cached = state["suite_report"]
    if cached is None:
        fresh = report_fn()
        if _is_full_suite_unmocked():
            state["suite_report"] = copy.deepcopy(fresh)
        return copy.deepcopy(fresh)
    return copy.deepcopy(cached)  # type: ignore[return-value]


@contextlib.contextmanager
def _fast_unrelated_cli_theorems():
    """
    Memoize deterministic pre-Wave-4 theorem verifiers during mocked CLI exit-gate
    tests (`rc_fail` / `rc_nolean`) so `cli.main` executes its real formatting and
    `summary_ok` exit-code gate on real pre-Wave-4 outputs without re-running slow
    unrelated Hensel/S-integer/5-adic searches on every wave's mocked failure check.
    """
    import collatz_analysis.boost_mechanisms as bm_mod
    import collatz_analysis.cli as cli_mod
    import collatz_analysis.cs_cegar_redteam as rt_mod
    import collatz_analysis.cs_forest_transfer as cft_mod
    import collatz_analysis.cs_sat_lyapunov as csl_mod

    prewave_memo = _shared_test_runtime_state()["prewave_memo"]
    assert isinstance(prewave_memo, dict)
    targets = (
        (cli_mod, "verify_beatty_sturmian_characterization"),
        (cli_mod, "analyze_tao_syracuse_mixing"),
        (cli_mod, "prove_surviving_diamond_threshold_k34"),
        (cli_mod, "compute_contractive_coalescence_sieve"),
        (cli_mod, "prove_2cycle_nonexistence_up_to_weight"),
        (cli_mod, "self_certify_garner_bootstrap"),
        (cli_mod, "prove_unconditional_mcycle_nonexistence"),
        (cli_mod, "prove_m92_nonexistence_hensel_certificate"),
        (cli_mod, "compute_brox_effective_finiteness_bounds"),
        (cli_mod, "classify_s_integer_1cycles_z_inv_30"),
        (cli_mod, "verify_cantor_cone_rigidity_and_uncertainty"),
        (cli_mod, "prove_multistep_hensel_mcycle_nonexistence"),
        (cli_mod, "classify_all_z_2cycles_and_3cycles"),
        (cli_mod, "classify_s_integer_2cycles_z_inv_30"),
        (cli_mod, "classify_5adic_unit_cycle_denominators"),
        (cli_mod, "verify_minimal_divergent_coalescence_obstruction"),
        (bm_mod, "verify_boost_three_line_counter_model_matrix"),
        (bm_mod, "verify_next_tier_boost_counter_model_matrix"),
        (cft_mod, "verify_all_weight_primitive_root_and_exact_division"),
        (cft_mod, "verify_wave3_one_generator_bijection_and_range_equivalence"),
        (csl_mod, "compute_sieved_survival_counts"),
    )

    def _make_memo_wrapper(orig_fn, tag: str):
        @wraps(orig_fn)
        def _inner(*args, **kwargs):
            arg_key = rt_mod._make_strict_memo_atom(args)
            kw_key = (
                tuple((k, rt_mod._make_strict_memo_atom(v)) for k, v in sorted(kwargs.items()))
                if kwargs
                else ()
            )
            key = (tag, arg_key, kw_key)
            if key not in prewave_memo:
                prewave_memo[key] = copy.deepcopy(orig_fn(*args, **kwargs))
            return copy.deepcopy(prewave_memo[key])

        return _inner

    with contextlib.ExitStack() as stack:
        for mod_obj, attr_name in targets:
            orig = getattr(mod_obj, attr_name)
            wrapped = _make_memo_wrapper(orig, f"{mod_obj.__name__}.{attr_name}")
            setattr(wrapped, "_orig_memo_target", orig)
            stack.enter_context(
                mock.patch.object(
                    mod_obj,
                    attr_name,
                    new=wrapped,
                )
            )
        yield

from collatz_analysis.boost_mechanisms import is_surviving_mod1296_class
from collatz_analysis.cs_cegar_redteam import (
    ALL_87_HENSEL_SURVIVORS,
    HENSEL_SURVIVORS_92_TO_95_32,
    HENSEL_SURVIVORS_95_NEW_55,
    audit_bounded_horizon_lyapunov_candidate,
    audit_minimal_counterexample_sieve,
    audit_obstruction_witness,
    audit_positive_cycle_exclusion_predicate,
    audit_track1_wave1_lp_cycles,
    audit_track1_wave2_lp_cycles,
    audit_track1_wave3_lp_cycles,
    audit_track2_wave1_sat_lyapunov,
    audit_track2_wave2_sat_lyapunov,
    audit_track2_wave3_sat_lyapunov,
    audit_track3_wave1_forest_transfer,
    audit_track3_wave2_forest_transfer,
    audit_track3_wave3_forest_transfer,
    audit_universality_gate,
    build_m1_q2_pos_catalog,
    build_m2_z_neg_catalog,
    build_m3_5x1_catalog,
    build_negative_syracuse_tree,
    build_positive_3x1_stress_bank,
    build_sturmian_negative_trajectory,
    generalized_affine_carry,
    int_iter_and_parity,
    is_negative_syracuse_forest_root,
    q2_compressed_step,
    q2_iter_and_parity,
    q2_mod_pow2_pow3,
    q2_v2,
    run_full_redteam_harness,
    trace_q2_cycle_from_parity,
    trace_z_neg_cycle,
    verify_all_weight_primitive_root_mod_pow3,
)


class TestM1Q2PosCounterModel(unittest.TestCase):
    def setUp(self) -> None:
        self.m1 = build_m1_q2_pos_catalog(max_generated_k=9, max_1cycle_w=20)

    def test_canonical_q2_cycles_and_generated_catalog(self) -> None:
        c19 = self.m1["canonical_19_5"]
        c29 = self.m1["canonical_29_5"]
        c1_5 = self.m1["canonical_1_5"]
        c1_125 = self.m1["canonical_1_125"]

        self.assertEqual(c19.x0, Fraction(19, 5))
        self.assertEqual(c19.period_k, 5)
        self.assertEqual(c19.weight_w, 3)
        self.assertEqual(c19.m_blocks, 1)
        self.assertEqual(c19.denom_gap, 5)

        self.assertEqual(c29.x0, Fraction(29, 5))
        self.assertEqual(c29.period_k, 5)
        self.assertEqual(c29.weight_w, 3)
        self.assertEqual(c29.m_blocks, 2)
        self.assertEqual(c29.denom_gap, 5)

        self.assertEqual(c1_5.x0, Fraction(1, 5))
        self.assertEqual(c1_125.x0, Fraction(1, 125))

        # Unique integer primitive cycle up to K = 9 is (1, 0) -> x0 = 2 (or 1 -> (1, 0))
        triv = self.m1["integer_trivial_cycles_found"]
        self.assertEqual(len(triv), 1)
        self.assertIn(triv[0].x0, (Fraction(1, 1), Fraction(2, 1)))

        gen = self.m1["generated_non_integer_cycles"]
        self.assertEqual(len(gen), 96)
        for witness in gen:
            self.assertTrue(witness.is_non_integer)
            self.assertTrue(witness.coprime_to_6)
            self.assertEqual(math.gcd(witness.denom_gap, 6), 1)
            self.assertGreater(witness.min_element, 0)
            end_x, pbits = q2_iter_and_parity(witness.x0, witness.period_k, q=3)
            self.assertEqual(end_x, witness.x0)
            self.assertEqual(pbits, witness.parity_vector)

    def test_m1_hypotheses_hold_vs_fail(self) -> None:
        status = self.m1["hypotheses_status"]
        self.assertTrue(status["positivity_x_gt_0"])
        self.assertTrue(status["affine_decomposition_universal"])
        self.assertTrue(status["bohm_sontacchi_cycle_equation"])
        self.assertTrue(status["negative_drift_2K_gt_3W"])
        self.assertTrue(status["spiral_block_identity"])
        self.assertTrue(status["local_congruences_mod_2A_3B"])
        self.assertTrue(status["entry_merger_algebraic_identity"])

        self.assertFalse(status["z_integrality_at_odd_primes_ge_5"])
        self.assertFalse(status["lower_well_ordering_of_domain"])
        self.assertFalse(status["valuation_archimedean_bound_2_pow_v2_le_x_plus_1"])
        self.assertFalse(status["one_equation_reaches_1"])

        # Verify exact mod 2^A * 3^B well-definedness on 19/5 and 29/5
        r_19_5_mod1296 = q2_mod_pow2_pow3(Fraction(19, 5), 4, 4)
        self.assertIsNotNone(r_19_5_mod1296)
        self.assertEqual((5 * r_19_5_mod1296) % 1296, 19)

        # Verify v_2(19/5 + 1) == 3 and 2^3 = 8 > 24/5 = 19/5 + 1
        self.assertEqual(q2_v2(Fraction(19, 5) + 1), 3)
        self.assertGreater(Fraction(1 << 3, 1), Fraction(19, 5) + 1)


class TestM2ZNegCounterModel(unittest.TestCase):
    def setUp(self) -> None:
        self.m2 = build_m2_z_neg_catalog(sturm_horizons=(20, 40, 80))

    def test_negative_cycles_and_cantor_cone_members(self) -> None:
        c1, c5, c17 = self.m2["cycles"]
        self.assertEqual((c1.seed, c1.period_k, c1.weight_w, c1.denom_gap), (-1, 1, 1, -1))
        self.assertEqual((c5.seed, c5.period_k, c5.weight_w, c5.denom_gap), (-5, 3, 2, -1))
        self.assertEqual((c17.seed, c17.period_k, c17.weight_w, c17.denom_gap), (-17, 11, 7, -139))

        # Every known negative cycle has nonempty Raney S_infty intersection
        self.assertIn(-1, c1.cantor_cone_members)
        self.assertTrue(len(c5.cantor_cone_members) >= 1)
        self.assertTrue(len(c17.cantor_cone_members) >= 1)

        # Signed-non-descending cycle minima satisfy forall k, T^k(x_min) >= x_min in Z
        self.assertEqual(self.m2["signed_non_descending_minima"], (-1, -10, -136))
        for x_min in self.m2["signed_non_descending_minima"]:
            cur = x_min
            for _ in range(25):
                self.assertGreaterEqual(cur, x_min)
                cur = (3 * cur + 1) >> 1 if (cur & 1) else (cur >> 1)

    def test_negative_syracuse_predecessor_trees_and_sturmian_orbits(self) -> None:
        self.assertTrue(is_negative_syracuse_forest_root(-43))
        self.assertFalse(is_negative_syracuse_forest_root(-1))
        self.assertFalse(is_negative_syracuse_forest_root(-5))
        self.assertFalse(is_negative_syracuse_forest_root(-17))

        tree_43 = build_negative_syracuse_tree(-43, max_depth=4)
        self.assertTrue(tree_43["all_edges_exact"])
        # In-degree-0 negative root -43 produces 2^(4+1) - 1 = 31 distinct nodes at depth 4
        self.assertEqual(tree_43["distinct_negative_nodes"], 31)
        self.assertEqual(tree_43["cycle_repeats_detected"], 0)

        # Cycle roots -1 and -5 produce self/cycle repeats inside d in {1..6}
        tree_1 = self.m2["trees"]["-1"]
        tree_5 = self.m2["trees"]["-5"]
        self.assertTrue(tree_1["all_edges_exact"])
        self.assertGreater(tree_1["cycle_repeats_detected"], 0)
        self.assertTrue(tree_5["all_edges_exact"])
        self.assertGreater(tree_5["cycle_repeats_detected"], 0)

        for st in self.m2["sturmian_S_infty_trajectories"]:
            self.assertTrue(st["stays_in_S_infty"])
            self.assertTrue(st["magnitude_grew"])
            self.assertLess(st["x_neg_end"], 0)

        # Backward congruence succeeds on -17, yet quotient y <= -1 fails positivity
        bwd = self.m2["backward_quotient_neg17_witness"]
        self.assertTrue(bwd["congruence_holds_yet_y_negative"])
        self.assertLessEqual(bwd["y_quotient"], -1)


class TestM3FiveXPlusOneCounterModel(unittest.TestCase):
    def setUp(self) -> None:
        self.m3 = build_m3_5x1_catalog(divergent_steps=250)

    def test_positive_cycles_and_divergent_like_orbits(self) -> None:
        c1, c13, c17 = self.m3["positive_cycles"]
        self.assertEqual((c1.seed, c1.period_k, c1.weight_w, c1.denom_gap), (1, 5, 2, 7))
        self.assertEqual((c13.seed, c13.period_k, c13.weight_w, c13.denom_gap), (13, 7, 3, 3))
        self.assertEqual((c17.seed, c17.period_k, c17.weight_w, c17.denom_gap), (17, 7, 3, 3))

        # Minimal non-descending counterexample for 5x+1 is n_min^(5) = 5 -> 13
        pre5 = self.m3["minimal_nondescending_seed_5"]
        self.assertEqual(pre5.classification, "preperiodic_nontrivial")
        self.assertFalse(pre5.reaches_one)
        self.assertFalse(pre5.drops_below_seed)

        # Seed 27 lies on the 17-cycle and never reaches 1
        cyc27 = self.m3["cycle_17_member_27"]
        self.assertEqual(cyc27.classification, "positive_cycle")
        self.assertFalse(cyc27.reaches_one)
        self.assertEqual(cyc27.period_k, 7)

        # Seed 7 (and 21, 31, 55) are divergent-like and never drop below 7
        div7 = self.m3["divergent_like_orbits"][0]
        self.assertEqual(div7.seed, 7)
        self.assertEqual(div7.classification, "divergent_like")
        self.assertFalse(div7.reaches_one)
        self.assertFalse(div7.drops_below_seed)
        self.assertGreater(div7.final_bit_length, 30)

        # 2 is ALSO a primitive root mod 5^w for w >= 1
        self.assertTrue(self.m3["hypotheses_status"]["two_is_primitive_root_mod_q_pow_w"])


class TestPositive3x1StressBankAndCegarGates(unittest.TestCase):
    def test_87_hensel_survivors_mersenne_glides_and_convergents(self) -> None:
        self.assertEqual(len(HENSEL_SURVIVORS_92_TO_95_32), 32)
        self.assertEqual(len(HENSEL_SURVIVORS_95_NEW_55), 55)
        self.assertEqual(len(ALL_87_HENSEL_SURVIVORS), 87)

        stress = build_positive_3x1_stress_bank(mersenne_k_min=10, mersenne_k_max=150)
        self.assertTrue(stress["core_lean_87_exact_match"])
        self.assertTrue(stress["all_87_drop_below_2_pow_71"])
        self.assertEqual(stress["mersenne_count"], 141)
        self.assertTrue(stress["mersenne_all_glide_exact"])
        self.assertEqual(len(stress["mersenne_mod1296_surviving_k"]), 114)
        self.assertTrue(stress["convergent_signs_verified"])
        self.assertGreaterEqual(stress["convergents_count"], 55)

    def test_hard_rule_1_universality_gate(self) -> None:
        ok = audit_universality_gate(
            "UniversalCycleCoprimality",
            axioms_used=("propext", "Classical.choice"),
        )
        self.assertTrue(ok.passed)
        self.assertEqual(ok.verdict, "REDTEAM-PASSED")

        bad_m = audit_universality_gate("FiniteM100Certificate", is_finite_m_table=True)
        self.assertFalse(bad_m.passed)

        bad_w = audit_universality_gate("BoundedWeightW10", is_bounded_weight_table=True)
        self.assertFalse(bad_w.passed)

        bad_ax = audit_universality_gate(
            "LiteratureAxiomDependent",
            axioms_used=("BarinaThreshold", "BakerLMNPowerBound"),
        )
        self.assertFalse(bad_ax.passed)
        self.assertEqual(len(bad_ax.violations), 2)

    def test_hard_rule_2_cycle_exclusion_gate(self) -> None:
        # 1. Naive positive drift gap 2^K > q^W leaks on M1 (19/5) and M3 (13)
        def naive_drift_only(x0: Fraction, bits: tuple[int, ...], q: int) -> bool:
            return x0 > 0 and (1 << len(bits)) > (q ** sum(bits))

        res_drift = audit_positive_cycle_exclusion_predicate("NaiveDriftGap", naive_drift_only)
        self.assertFalse(res_drift.passed)
        self.assertFalse(res_drift.fails_on_m1)
        self.assertFalse(res_drift.fails_on_m3)

        # 2. Z-integrality without x0 > 0 leaks on M2 (-1, -5, -17)
        def z_int_no_sign(x0: Fraction, bits: tuple[int, ...], q: int) -> bool:
            return x0.denominator == 1 and q == 3 and len(bits) >= 1

        res_nosign = audit_positive_cycle_exclusion_predicate("ZIntNoSign", z_int_no_sign)
        self.assertFalse(res_nosign.passed)
        self.assertTrue(res_nosign.fails_on_m1)
        self.assertFalse(res_nosign.fails_on_m2)

        # 3. Positivity + Z-integrality without q == 3 leaks on M3 (5x+1: 13, 17)
        def pos_z_any_q(x0: Fraction, bits: tuple[int, ...], q: int) -> bool:
            return x0 > 0 and x0.denominator == 1 and (1 << len(bits)) > (q ** sum(bits))

        res_any_q = audit_positive_cycle_exclusion_predicate("PosZAnyQ", pos_z_any_q)
        self.assertFalse(res_any_q.passed)
        self.assertTrue(res_any_q.fails_on_m1)
        self.assertTrue(res_any_q.fails_on_m2)
        self.assertFalse(res_any_q.fails_on_m3)

        # 4. Exact trivial-cycle characterization passes all 3 counter-models
        def exact_z_plus_3x1_trivial(x0: Fraction, bits: tuple[int, ...], q: int) -> bool:
            return (
                q == 3
                and x0 > 0
                and x0.denominator == 1
                and x0 in (Fraction(1, 1), Fraction(2, 1))
            )

        res_exact = audit_positive_cycle_exclusion_predicate(
            "ExactTrivialCycle", exact_z_plus_3x1_trivial
        )
        self.assertTrue(res_exact.passed)
        self.assertEqual(res_exact.verdict, "REDTEAM-PASSED")

    def test_hard_rule_2_bounded_horizon_lyapunov_falsifier(self) -> None:
        # Any bounded-horizon ranking function V(x) = log(x + 1) + bounded_mod_bonus
        # is defeated by Mersenne seeds 2^k - 1 in IsSurvivingMod1296Class for k > horizon!
        def shifted_log_potential(x: Fraction, _q: int) -> float:
            val = float(x)
            return math.log(abs(val) + 1.0)

        res_h12 = audit_bounded_horizon_lyapunov_candidate(
            "BoundedHorizon12LogPotential",
            shifted_log_potential,
            horizon_steps=12,
            sieved_mod1296_only=True,
        )
        self.assertFalse(res_h12.passed)
        self.assertFalse(res_h12.holds_on_z_plus)
        self.assertIsNotNone(res_h12.minimal_counterexample)
        self.assertIn("Mersenne seed", str(res_h12.minimal_counterexample))

    def test_minimal_counterexample_sieve_auditor_catches_subtle_bugs(self) -> None:
        # 1. Existing Mod-1296 sieve passes cleanly
        res_1296 = audit_minimal_counterexample_sieve(
            "Mod1296Sieve",
            is_surviving_mod1296_class,
            modulus=1296,
            witness_rules={
                2: (1, ()),  # even -> T^1(n) < n for n >= 2
                1275: (4, (1, 1, 1, 1, 0, 1, 1, 1, 0, 0)),  # 2-stage Garden-of-Eden escape
            },
            min_n_threshold=2,
        )
        self.assertTrue(res_1296["passed"])
        self.assertEqual(res_1296["surviving_count"], 131)

        # 2. Non-contractive (L=5, b=3, 32 > 27) rule on r = 47 mod 144 is caught!
        res_noncontr = audit_minimal_counterexample_sieve(
            "BuggyNonContractiveRule",
            lambda n: (n % 144) != 47,
            modulus=144,
            witness_rules={47: (0, (1, 1, 1, 0, 0))},
            min_n_threshold=2,
        )
        self.assertFalse(res_noncontr["passed"])
        self.assertGreater(len(res_noncontr["rule_failures"]), 0)

        # 3. Small-n carry-offset exception detector:
        # At r = 25 (mod 256), K = 8 has parity vector (1, 0, 1, 1, 0, 0, 1, 1) of weight 5,
        # so 3^5 = 243 < 256 = 2^8 (strictly contractive for all n >= 27!),
        # YET at small n = 25, T^8(25) = 26 > 25!
        res_small_n_bug = audit_minimal_counterexample_sieve(
            "UncheckedSmallNForwardRule",
            lambda n: (n % 256) != 25,
            modulus=256,
            witness_rules={25: (8, ())},
            min_n_threshold=2,
        )
        self.assertFalse(res_small_n_bug["passed"])
        self.assertEqual(len(res_small_n_bug["rule_failures"]), 0)
        self.assertGreater(len(res_small_n_bug["small_n_exceptions"]), 0)
        self.assertEqual(res_small_n_bug["small_n_exceptions"][0][1], 25)

    def test_obstruction_witness_verifier_and_primitive_root_audit(self) -> None:
        # Bounded-modulus LP cycle obstruction witness: 19/5 satisfies all mod 1296 spiral laws
        # yet is NOT in {1, 2}
        w_19_5 = trace_q2_cycle_from_parity((1, 1, 1, 0, 0))
        obs = audit_obstruction_witness(
            "Mod1296RationalPseudoCycleObstruction",
            hypotheses_hold=lambda w: (
                w.x0 > 0
                and w.coprime_to_6
                and q2_iter_and_parity(w.x0, w.period_k)[0] == w.x0
            ),
            target_property_holds=lambda w: w.x0 in (Fraction(1, 1), Fraction(2, 1)),
            witness=w_19_5,
        )
        self.assertTrue(obs.passed)
        self.assertEqual(obs.verdict, "REDTEAM-PASSED")

        # Vacuous/invalid witness is rejected
        bad_obs = audit_obstruction_witness(
            "InvalidVacuousWitness",
            hypotheses_hold=lambda w: w.x0 < 0,
            target_property_holds=lambda w: False,
            witness=w_19_5,
        )
        self.assertFalse(bad_obs.passed)

        prim3 = verify_all_weight_primitive_root_mod_pow3(max_w=7)
        self.assertTrue(prim3["three_adic_lifting_verified"])
        self.assertTrue(prim3["unit_surjectivity_verified"])
        self.assertTrue(prim3["backward_congruence_verified"])
        self.assertIsNone(prim3["q0_nonpositive_y_counterexample"])

    def test_full_harness_and_zero_pii_hygiene(self) -> None:
        full = run_full_redteam_harness()
        self.assertTrue(full["all_baseline_checks_green"])

        # Verify zero PII or local filesystem absolute paths in owned files
        tests_file = Path(__file__).resolve()
        mod_file = tests_file.parent.parent / "cs_cegar_redteam.py"
        win_users_token = "Us" + "ers" + "\\"
        win_users_fwd = "Us" + "ers/"
        unix_home_prefix = "/" + "home" + "/"
        for fpath in (mod_file, tests_file):
            content = fpath.read_text(encoding="utf-8")
            self.assertNotIn(win_users_token, content)
            self.assertNotIn(win_users_fwd, content)
            self.assertNotIn(unix_home_prefix, content)

    def test_track1_wave1_lp_cycles_cegar_audit(self) -> None:
        t1_audit = audit_track1_wave1_lp_cycles()
        self.assertTrue(t1_audit["passed"])
        self.assertEqual(t1_audit["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t1_audit["t1_boundary_ok"])
        self.assertTrue(t1_audit["t2_band_kills_w_le_4"])
        self.assertEqual(t1_audit["sharper_mod48_6classes"], (7, 11, 23, 31, 43, 47))
        self.assertTrue(t1_audit["t3_m1_m2_m3_clean"])
        self.assertTrue(t1_audit["t4_obstruction_ok"])

    def test_track3_wave1_forest_transfer_cegar_audit(self) -> None:
        t3_audit = audit_track3_wave1_forest_transfer()
        self.assertTrue(t3_audit["passed"])
        self.assertEqual(t3_audit["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t3_audit["hensel_87_ok"])
        self.assertTrue(t3_audit["nat_no_underflow_ok"])
        self.assertTrue(t3_audit["coset_balance_ok"])
        self.assertTrue(t3_audit["counter_model_gate_passed"])

    def test_track2_wave1_sat_lyapunov_cegar_audit(self) -> None:
        t2_audit = audit_track2_wave1_sat_lyapunov()
        self.assertTrue(t2_audit["passed"])
        self.assertEqual(t2_audit["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t2_audit["interleaved_srs_ok"])
        self.assertTrue(t2_audit["arctic_k0_ok"])
        self.assertTrue(t2_audit["pumping_ok"])
        self.assertEqual(t2_audit["mod46656_surviving_count"], 2674)
        self.assertTrue(t2_audit["mod46656_sweep_ok"])
        self.assertTrue(t2_audit["empty_head_ok"])
        self.assertTrue(t2_audit["u1_eq_1_w5_ok"])
        self.assertTrue(t2_audit["counter_model_gate_passed"])

    def test_track1_wave2_lp_cycles_cegar_audit(self) -> None:
        t1_w2 = audit_track1_wave2_lp_cycles()
        self.assertTrue(t1_w2["passed"])
        self.assertEqual(t1_w2["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t1_w2["t5_ok"])
        self.assertTrue(t1_w2["t6_ok"])
        self.assertEqual(t1_w2["convergent_squeeze_hits"], 0)
        self.assertTrue(t1_w2["t7_ok"])
        self.assertTrue(t1_w2["t8_ok"])
        self.assertEqual(t1_w2["mod96_8classes"], (7, 31, 47, 59, 71, 79, 91, 95))

    def test_track3_wave2_forest_transfer_cegar_audit(self) -> None:
        t3_w2 = audit_track3_wave2_forest_transfer()
        self.assertTrue(t3_w2["passed"])
        self.assertEqual(t3_w2["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t3_w2["t3_8_excursion_ok"])
        self.assertTrue(t3_w2["t3_9_boundary_ok"])
        self.assertTrue(t3_w2["m1_m2_subcritical_separation_ok"])
        self.assertTrue(t3_w2["t3_10_11_ok"])
        self.assertTrue(t3_w2["t3_12_ok"])
        self.assertTrue(t3_w2["wave2_cert_ok"])

    def test_track2_wave2_sat_lyapunov_cegar_audit(self) -> None:
        falsified_k0 = audit_track2_wave2_sat_lyapunov(require_k_ge_1=False)
        self.assertFalse(falsified_k0["passed"])
        self.assertEqual(falsified_k0["verdict"], "FALSIFIED")
        self.assertTrue(falsified_k0["k0_spurious_detected_at_27"])

        fixed_k1 = audit_track2_wave2_sat_lyapunov(require_k_ge_1=True)
        self.assertTrue(fixed_k1["passed"])
        self.assertEqual(fixed_k1["verdict"], "REDTEAM-PASSED")
        self.assertTrue(fixed_k1["t2_4_ok"])
        self.assertTrue(fixed_k1["t2_5_ok"])
        self.assertTrue(fixed_k1["pumping_373248_ok"])

    def test_track3_wave3_forest_transfer_cegar_audit(self) -> None:
        t3_w3 = audit_track3_wave3_forest_transfer()
        self.assertTrue(t3_w3["passed"])
        self.assertEqual(t3_w3["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t3_w3["t3_16_boundary_ok"])
        self.assertTrue(t3_w3["mersenne_bijection_ok"])
        self.assertTrue(t3_w3["wave3_cert_ok"])

    def test_track2_wave3_sat_lyapunov_cegar_audit(self) -> None:
        t2_w3 = audit_track2_wave3_sat_lyapunov()
        self.assertTrue(t2_w3["passed"])
        self.assertEqual(t2_w3["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t2_w3["t2_7_ok"])
        self.assertTrue(t2_w3["t2_8_ok"])
        self.assertTrue(t2_w3["t2_9_ok"])
        self.assertTrue(t2_w3["gate3_ok"])

    def test_track1_wave3_lp_cycles_cegar_audit(self) -> None:
        t1_w3 = audit_track1_wave3_lp_cycles()
        self.assertTrue(t1_w3["passed"])
        self.assertEqual(t1_w3["verdict"], "REDTEAM-PASSED")
        self.assertTrue(t1_w3["t9_ok"])
        self.assertEqual(t1_w3["conv_17squeeze_hits"], 0)
        self.assertTrue(t1_w3["cubic_gap_ok"])
        self.assertTrue(t1_w3["t10_ok"])
        self.assertTrue(t1_w3["t11_ok"])


class TestWave4WholeSpaceAndWitnessBank(unittest.TestCase):
    def test_witness_bank_schema_idempotent_append_and_rejection_gate(self) -> None:
        import shutil
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            REQUIRED_WITNESS_DOMAINS,
            append_falsified_hypothesis_record,
            append_witness_to_bank,
            default_witness_bank_path,
            evaluate_hypothesis_against_witness_bank,
            load_witness_bank,
        )

        bank = load_witness_bank()
        self.assertEqual(tuple(bank["domains"].keys()), REQUIRED_WITNESS_DOMAINS)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 6)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_bank = Path(tmpdir) / "witness_bank.json"
            shutil.copyfile(default_witness_bank_path(), tmp_bank)

            # Idempotent duplicate witness append returns False; new witness returns True
            self.assertFalse(
                append_witness_to_bank(
                    "z_pos_high_glide",
                    {"witness_id": "ZPOS_N27_MOD373248_MIN", "seed": 27},
                    bank_path=tmp_bank,
                )
            )
            self.assertTrue(
                append_witness_to_bank(
                    "z_pos_high_glide",
                    {"witness_id": "ZPOS_SYNTHETIC_TEST_703", "seed": 703},
                    bank_path=tmp_bank,
                )
            )
            self.assertFalse(
                append_witness_to_bank(
                    "z_pos_high_glide",
                    {"witness_id": "ZPOS_SYNTHETIC_TEST_703", "seed": 703},
                    bank_path=tmp_bank,
                )
            )

            # Invalid domain or empty witness_id raises ValueError
            with self.assertRaises(ValueError):
                append_witness_to_bank("unknown_domain", {"witness_id": "X"}, bank_path=tmp_bank)
            with self.assertRaises(ValueError):
                append_witness_to_bank("z_pos_high_glide", {"witness_id": ""}, bank_path=tmp_bank)

            # Hypothesis failing on M1 is caught and recorded idempotently
            gate_fail = evaluate_hypothesis_against_witness_bank(
                "NaiveDenominatorEq1",
                lambda _dom, e: int(e.get("denominator", 1)) == 1,
                domains=("m1_q2_pos",),
                bank_path=tmp_bank,
                record_failure=True,
                branch="P3",
                statement="All positive cycles have denominator 1.",
            )
            self.assertFalse(gate_fail["passed"])
            self.assertEqual(gate_fail["minimal_failure"], ("m1_q2_pos", "M1_19_OVER_5_ONE_BLOCK"))
            self.assertFalse(
                append_falsified_hypothesis_record(
                    {"hypothesis_id": "NaiveDenominatorEq1", "status": "FALSIFIED"},
                    bank_path=tmp_bank,
                )
            )

            gate_pass = evaluate_hypothesis_against_witness_bank(
                "WitnessIdNonEmpty",
                lambda _dom, e: len(str(e["witness_id"])) > 0,
                bank_path=tmp_bank,
            )
            self.assertTrue(gate_pass["passed"])

    def test_wave4_whole_space_paradigms_and_cousin_benchmark(self) -> None:
        from collatz_analysis.cs_cegar_redteam import (
            core2_pos,
            core3_pos,
            cousin_diamond_phi,
            cousin_diamond_step_int,
            cousin_diamond_step_q6,
            run_wave4_whole_space_campaign,
        )

        # Boundary checks on core2_pos, core3_pos, cousin_diamond_phi, and cousin_diamond_step_q6
        with self.assertRaises(ValueError):
            core3_pos(0)
        with self.assertRaises(ValueError):
            core2_pos(0)
        with self.assertRaises(ValueError):
            cousin_diamond_phi(0)
        with self.assertRaises(ValueError):
            cousin_diamond_step_q6(Fraction(1, 6))

        self.assertEqual(cousin_diamond_step_int(1), 2)
        self.assertEqual(cousin_diamond_step_int(2), 1)
        self.assertEqual(cousin_diamond_step_int(8), 2)

        w4 = run_wave4_whole_space_campaign()
        self.assertTrue(w4["passed"])
        self.assertEqual(w4["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w4["h1_berg_meinardus"]["strictly_gt_one"])
        self.assertTrue(w4["h2_furstenberg"]["hypothesis_falsified"])
        self.assertTrue(w4["h3_pade_and_resultant"]["pade_explosion_verified"])
        self.assertTrue(w4["h3_pade_and_resultant"]["resultant_identities_verified"])
        self.assertTrue(w4["h4_presburger_and_sos"]["one_sided_presburger_hits_pow2_verified"])
        self.assertTrue(w4["h5_cousin_and_synthesis"]["cousin_holdout_verified"])
        self.assertEqual(w4["h5_cousin_and_synthesis"]["true_syracuse_minimal_falsifier_odd"], 17)

    def test_wave4_zero_pii_and_lean4_zero_axioms(self) -> None:
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        win_users_token = "Us" + "ers" + "\\"
        win_users_fwd = "Us" + "ers/"
        unix_home_prefix = "/" + "home" + "/"
        for rel in (
            "PROOF_SPACE_LEDGER.md",
            "witness_bank.json",
            "cs_cegar_redteam.py",
            "CollatzFormal/Wave4WholeSpace.lean",
        ):
            fpath = pkg_dir / rel
            self.assertTrue(fpath.is_file(), f"Missing expected file {rel}")
            txt = fpath.read_text(encoding="utf-8")
            self.assertNotIn(win_users_token, txt)
            self.assertNotIn(win_users_fwd, txt)
            self.assertNotIn(unix_home_prefix, txt)

        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertGreaterEqual(res["theorems_audited"], 1379)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 541)
        ax_map = res["axioms_by_theorem"]
        for thm in (
            "berg_meinardus_radial_hardy_norm_gt_one",
            "berg_meinardus_rational_and_bergman_norm_gt_one",
            "berg_meinardus_weighted_bergman_and_exp_instances",
            "presburger_invariant_separator_collapse",
            "one_sided_presburger_infinite_forward_hits_one",
            "no_one_sided_presburger_divergent_certificate",
            "monotone_ranking_function_r_step_impossibility",
            "two_block_brox_resultant_identities",
            "two_block_quotient_mersenne_gcd_and_mod3_lock",
            "cousin_diamond_phi_strict_descent",
            "cousin_diamond_global_convergence",
            "cousin_diamond_unbounded_mersenne_glide",
            "cousin_diamond_mod_pow2_pow3_potential_impossibility",
            "cousin_diamond_no_finite_dfa_trace_language",
            "cousin_diamond_counter_model_and_antagonism_witnesses",
            "syracuse_laurent_valuation_monomial_impossibility",
            "one_generator_weight_le_five_never_surviving_mod373248",
            "collatz_standard_iff_mod373248_unique_first_hit_weight_ge_six",
            "mod373248_min_weight_six_witness_184111",
        ):
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )
        self.assertEqual(ax_map["cousin_diamond_counter_model_and_antagonism_witnesses"], [])
        self.assertEqual(ax_map["mod373248_min_weight_six_witness_184111"], [])

    def test_wave4_witness_bank_referential_and_ground_truth_validation(self) -> None:
        import json
        import shutil
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_coercive_v2_syracuse,
            _dynamic_pred_core3_syracuse,
            _dynamic_pred_pade_low_degree_extrapolation,
            _dynamic_pred_quadratic_peak_bound,
            _dynamic_pred_sign_blind_cycle_divisibility,
            append_falsified_hypothesis_record,
            default_witness_bank_path,
            evaluate_hypothesis_against_witness_bank,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertEqual(truth["failed_witness_ids"], ())
        self.assertGreaterEqual(truth["verified_witness_count"], 32)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_bank = Path(tmpdir) / "witness_bank.json"
            shutil.copyfile(default_witness_bank_path(), tmp_bank)

            # Dangling minimal_witness_id or secondary_witness_id must raise ValueError
            with self.assertRaises(ValueError):
                append_falsified_hypothesis_record(
                    {
                        "hypothesis_id": "DanglingRefTest",
                        "status": "FALSIFIED",
                        "minimal_witness_id": "NON_EXISTENT_WITNESS_ID",
                    },
                    bank_path=tmp_bank,
                )
            with self.assertRaises(ValueError):
                append_falsified_hypothesis_record(
                    {
                        "hypothesis_id": "DanglingSecRefTest",
                        "status": "FALSIFIED",
                        "minimal_witness_id": "ZPOS_N27_MOD373248_MIN",
                        "secondary_witness_id": "NON_EXISTENT_SECONDARY_ID",
                    },
                    bank_path=tmp_bank,
                )

            # Corrupting JSON on disk with dangling ID is caught by load_witness_bank
            corrupted = json.loads(tmp_bank.read_text(encoding="utf-8"))
            corrupted["falsified_hypotheses"].append(
                {
                    "hypothesis_id": "DiskCorruptedHyp",
                    "status": "FALSIFIED",
                    "minimal_witness_id": "MISSING_ID",
                }
            )
            tmp_bank.write_text(json.dumps(corrupted), encoding="utf-8")
            with self.assertRaises(ValueError):
                load_witness_bank(tmp_bank)

            # Dynamic predicates catch brand-new witness IDs purely by mathematical evaluation
            fresh_bank = Path(tmpdir) / "fresh_bank.json"
            base = json.loads(default_witness_bank_path().read_text(encoding="utf-8"))
            base["falsified_hypotheses"] = []
            base["domains"]["z_pos_high_glide"] = [
                {"witness_id": "FRESH_ID_A", "seed": 17, "kills_mechanisms": ["test"]},
                {"witness_id": "FRESH_ID_B", "seed": 9, "kills_mechanisms": ["test"]},
                {"witness_id": "FRESH_ID_C", "seed": 27, "kills_mechanisms": ["test"]},
            ]
            base["domains"]["m2_z_neg"] = [
                {
                    "witness_id": "FRESH_NEG_ID",
                    "seed": -17,
                    "orbit": [-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34],
                    "kills_mechanisms": ["test"],
                }
            ]
            base["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "FRESH_PADE_ID",
                    "a1": "1/3",
                    "a2": "-1/3",
                    "degree_n": 6,
                    "kills_mechanisms": ["test"],
                }
            ]
            fresh_bank.write_text(json.dumps(base), encoding="utf-8")

            r1 = evaluate_hypothesis_against_witness_bank(
                "FreshCore3", _dynamic_pred_core3_syracuse, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r1["minimal_failure"], ("z_pos_high_glide", "FRESH_ID_A"))
            r2 = evaluate_hypothesis_against_witness_bank(
                "FreshCoerciveV2", _dynamic_pred_coercive_v2_syracuse, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r2["minimal_failure"], ("z_pos_high_glide", "FRESH_ID_B"))
            r3 = evaluate_hypothesis_against_witness_bank(
                "FreshQuadPeak", _dynamic_pred_quadratic_peak_bound, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r3["minimal_failure"], ("z_pos_high_glide", "FRESH_ID_C"))
            r4 = evaluate_hypothesis_against_witness_bank(
                "FreshSignBlind", _dynamic_pred_sign_blind_cycle_divisibility, ("m2_z_neg",), fresh_bank
            )
            self.assertEqual(r4["minimal_failure"], ("m2_z_neg", "FRESH_NEG_ID"))
            r5 = evaluate_hypothesis_against_witness_bank(
                "FreshPade", _dynamic_pred_pade_low_degree_extrapolation, ("log2_3_convergents",), fresh_bank
            )
            self.assertEqual(r5["minimal_failure"], ("log2_3_convergents", "FRESH_PADE_ID"))

    def test_wave4_pade_folded_basis_and_boundary_guards(self) -> None:
        import decimal
        from collatz_analysis.cs_cegar_redteam import (
            _dec_neg_log1m,
            _solve_folded_symmetric_type2_diag,
            _solve_type1_and_type2_hermite_pade,
        )

        # Domain boundary guards
        for bad_a in (Fraction(1, 1), Fraction(-1, 1), Fraction(3, 2)):
            with self.assertRaises(ValueError):
                _dec_neg_log1m(bad_a)
        with self.assertRaises(ValueError):
            _solve_type1_and_type2_hermite_pade(Fraction(1, 3), Fraction(-1, 3), 0)
        with self.assertRaises(ValueError):
            _solve_type1_and_type2_hermite_pade(Fraction(0, 1), Fraction(1, 3), 2)
        with self.assertRaises(ValueError):
            _solve_type1_and_type2_hermite_pade(Fraction(1, 3), Fraction(1, 3), 2)

        # High-|a| precision check at a = 9/10 (-log(1/10) = log(10)) where 1200-term series truncated
        with decimal.localcontext() as ctx:
            ctx.prec = 120
            ln10 = decimal.Decimal(10).ln()
            val_9_10 = _dec_neg_log1m(Fraction(9, 10), prec=120)
            self.assertLess(abs(val_9_10 - ln10), decimal.Decimal(10) ** (-115))

        # Folded symmetric {2,3}-smooth basis (1/3, -1/3): low-degree diagonal < 0, step-line & n=55 > 0
        sym6 = _solve_type1_and_type2_hermite_pade(Fraction(1, 3), Fraction(-1, 3), 6)
        self.assertLess(sym6["type2_err_log2"], -9.9)
        self.assertGreater(sym6["type2_offdiag_n1_n_err_log2"], 10.0)
        self.assertTrue(sym6["stepline_casorati_det_nonzero"])
        sym55 = _solve_folded_symmetric_type2_diag(Fraction(1, 3), 55)
        self.assertGreater(sym55["err_log2"], 7.0)

    def test_wave4_exact_ast_large_int_laurent_barrier_and_backward_tree(self) -> None:
        from collatz_analysis.cs_cegar_redteam import (
            _eval_nonlocal_ast,
            audit_syracuse_laurent_valuation_monomial_barrier,
            cousin_diamond_step_int,
            synthesize_and_redteam_backward_quotient_tree_invariants,
            synthesize_nonlocal_cousin_invariant_and_redteam_collatz,
        )

        # Regression test for 2048-bit saturation bug at x = 1 << 260
        legacy_deg4_ast = ("sq", ("sq", ("mul", ("x",), ("c3_xp1",))))
        big_x = 1 << 260
        self.assertLess(
            _eval_nonlocal_ast(legacy_deg4_ast, cousin_diamond_step_int(big_x)),
            _eval_nonlocal_ast(legacy_deg4_ast, big_x),
        )
        syn = synthesize_nonlocal_cousin_invariant_and_redteam_collatz()
        self.assertEqual(syn["cousin_synthesized_node_count"], 3)
        self.assertLess(
            _eval_nonlocal_ast(syn["cousin_synthesized_ast"], cousin_diamond_step_int(big_x)),
            _eval_nonlocal_ast(syn["cousin_synthesized_ast"], big_x),
        )

        laurent = audit_syracuse_laurent_valuation_monomial_barrier(max_abs_exp=6)
        self.assertTrue(laurent["laurent_monomial_barrier_verified"])
        self.assertEqual(laurent["laurent_surviving_triples"], 0)

        tree = synthesize_and_redteam_backward_quotient_tree_invariants()
        self.assertTrue(tree["mod512_nine_step_weight_ge6_verified"])
        self.assertTrue(tree["weight_le_5_mod373248_disjoint_verified"])
        self.assertTrue(tree["sharp_weight_6_witness_184111_verified"])
        self.assertTrue(tree["q_ray_strict_growth_verified"])
        self.assertTrue(tree["backward_tree_y_monotone_falsified"])


class TestWave5WholeSpaceCampaign(unittest.TestCase):
    def test_wave5_campaign_all_four_fronts_and_witness_bank(self) -> None:
        from collatz_analysis.cs_cegar_redteam import (
            audit_w5_front_a_nonradial_preimage_superharmonicity,
            audit_w5_front_b_cousin_diamond2_multiterm_and_nontri_matrices,
            audit_w5_front_c_beukers_rhin_mblock_and_antipodal_primes,
            audit_w5_front_d_coupled_q_rays_and_pi2_calibration,
            run_wave5_whole_space_campaign,
        )

        w5 = run_wave5_whole_space_campaign()
        self.assertTrue(w5["passed"])
        self.assertEqual(w5["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w5["witness_bank_ground_truth_verified"])
        self.assertGreaterEqual(w5["witness_bank_total_entries"], 41)
        self.assertGreaterEqual(w5["witness_bank_falsified_count"], 12)

        fa = audit_w5_front_a_nonradial_preimage_superharmonicity()
        self.assertTrue(fa["barrier_verified"])
        self.assertTrue(fa["stopping_time_model_contraction_verified"])
        self.assertTrue(fa["z_j_valuation_constancy_verified"])
        self.assertTrue(fa["z_j_modular_repetition_verified"])

        fb = audit_w5_front_b_cousin_diamond2_multiterm_and_nontri_matrices()
        self.assertTrue(fb["cousin_diamond2_global_descent_verified"])
        self.assertTrue(fb["cousin_diamond2_syracuse_witnesses_verified"])
        self.assertEqual(fb["cousin_diamond2_single_laurent_survivors"], 0)
        self.assertTrue(fb["cousin_diamond2_countermodels_verified"])
        self.assertTrue(fb["cousin_diamond2_q6_matches_int_verified"])
        self.assertTrue(fb["two_term_w4_trap_and_rebound_falsifier_verified"])
        self.assertTrue(fb["non_triangular_sandwich_collapse_verified"])

        fc = audit_w5_front_c_beukers_rhin_mblock_and_antipodal_primes()
        self.assertTrue(fc["beukers_rhin_explosion_verified"])
        self.assertTrue(fc["beukers_rhin_series_cross_verified"])
        self.assertTrue(fc["mblock_resultant_identities_verified"])
        self.assertTrue(fc["one_block_even_even_impossible_verified"])
        self.assertEqual(fc["antipodal_prime_count_lt_300"], 28)
        self.assertTrue(fc["antipodal_primes_and_m1_separation_verified"])

        fd = audit_w5_front_d_coupled_q_rays_and_pi2_calibration()
        self.assertTrue(fd["q_ray_affine_and_382_per_729_verified"])
        self.assertTrue(fd["q_pos_universal_first_hit_verified"])
        self.assertTrue(fd["length_le_7_mod373248_disjoint_verified"])
        self.assertTrue(fd["pi2_skolem_box_and_cousin_poly_bound_verified"])

    def test_wave5_boundary_guards_and_synthetic_dynamic_predicates(self) -> None:
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _beukers_rhin_2d_beta_series,
            _dynamic_pred_antipodal_prime_without_z_integrality,
            _dynamic_pred_beukers_rhin_const_elim_converges,
            _dynamic_pred_cousin_diamond2_omits_odd_pow3_cone,
            _dynamic_pred_glide_laurent_2term_syracuse,
            _dynamic_pred_periodic_valuation_decay,
            _dynamic_pred_pos_2term_valuation_syracuse,
            _solve_beukers_rhin_2d_and_const_elimination,
            cousin_diamond2_phi,
            cousin_diamond2_step_int,
            cousin_diamond2_step_q6,
            default_witness_bank_path,
            evaluate_hypothesis_against_witness_bank,
        )

        # Explicit boundary & error-path checks
        for bad_q in (0, -3, 2, 4):
            with self.assertRaises(ValueError):
                cousin_diamond2_step_int(7, q=bad_q)
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond2_step_q6(bad_frac)
        for bad_x in (0, -1, -5):
            with self.assertRaises(ValueError):
                cousin_diamond2_phi(bad_x)
        with self.assertRaises(ValueError):
            _solve_beukers_rhin_2d_and_const_elimination(0)
        with self.assertRaises(ValueError):
            _beukers_rhin_2d_beta_series(0)
        with self.assertRaises(ValueError):
            _beukers_rhin_2d_beta_series(1, terms=0)
        with self.assertRaises(ValueError):
            _beukers_rhin_2d_beta_series(1, prec=10)

        # Regression checks for 2D Euler-Rhin integral solver vs exact Beta series (including n > 6)
        br1 = _solve_beukers_rhin_2d_and_const_elimination(1)
        br5 = _solve_beukers_rhin_2d_and_const_elimination(5)
        br7 = _solve_beukers_rhin_2d_and_const_elimination(7)
        br8 = _solve_beukers_rhin_2d_and_const_elimination(8)
        self.assertGreater(br1["symbolic_vs_series_diff"], 0.0)
        self.assertLess(br1["symbolic_vs_series_diff"], 1e-40)
        self.assertGreater(br5["symbolic_vs_series_diff"], 0.0)
        self.assertLess(br5["symbolic_vs_series_diff"], 1e-40)
        self.assertGreater(br7["symbolic_vs_series_diff"], 0.0)
        self.assertLess(br7["symbolic_vs_series_diff"], 1e-40)
        self.assertGreater(br8["symbolic_vs_series_diff"], 0.0)
        self.assertLess(br8["symbolic_vs_series_diff"], 1e-40)
        self.assertGreater(br1["integral_2d_log2"], -6.4)
        self.assertLess(br1["integral_2d_log2"], -6.2)
        self.assertGreater(br5["integral_2d_log2"], -27.9)
        self.assertLess(br5["integral_2d_log2"], -27.7)
        self.assertGreater(br1["nonsep_2d_err_log2"], 3.4)
        self.assertLess(br1["nonsep_2d_err_log2"], 3.5)
        self.assertGreater(br5["nonsep_2d_err_log2"], 18.5)
        self.assertLess(br5["nonsep_2d_err_log2"], 18.6)

        # Edge values, x = 53 = 2*3^3 - 1 regression, & large-bit inputs on T_diamond2
        self.assertEqual(cousin_diamond2_step_int(0), 0)
        self.assertEqual(cousin_diamond2_step_int(1), 2)
        self.assertEqual(cousin_diamond2_step_int(2), 1)
        self.assertEqual(cousin_diamond2_step_int(-1), -1)
        self.assertEqual(cousin_diamond2_step_int(53), 40)
        self.assertEqual(cousin_diamond2_step_q6(Fraction(53, 1)), Fraction(40, 1))
        big = (1 << 250) - 1
        self.assertLess(cousin_diamond2_phi(cousin_diamond2_step_int(big)), cousin_diamond2_phi(big))

        # Dynamic witness-bank predicates on brand-new synthetic witness IDs
        with tempfile.TemporaryDirectory() as tmpdir:
            fresh_bank = Path(tmpdir) / "fresh_w5_bank.json"
            base = json.loads(default_witness_bank_path().read_text(encoding="utf-8"))
            base["falsified_hypotheses"] = []
            base["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_SPINE_Z",
                    "seed": 85,
                    "sibling_seed": 5461,
                    "kills_mechanisms": ["test"],
                },
                {
                    "witness_id": "SYNTH_POS2_3",
                    "seed": 3,
                    "kills_mechanisms": ["test"],
                },
                {
                    "witness_id": "SYNTH_REBOUND_13",
                    "seed": 13,
                    "kills_mechanisms": ["test"],
                },
                {
                    "witness_id": "SYNTH_ODD_POW3_53",
                    "seed": 53,
                    "cousin_diamond2_next": 40,
                    "kills_mechanisms": ["test"],
                },
            ]
            base["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_M1_211_13",
                    "x0": "211/13",
                    "m_blocks": 1,
                    "period_k": 8,
                    "weight_w": 5,
                    "kills_mechanisms": ["test"],
                }
            ]
            base["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_BR_N5",
                    "beukers_degree_n": 5,
                    "kills_mechanisms": ["test"],
                }
            ]
            fresh_bank.write_text(json.dumps(base), encoding="utf-8")

            r_sp = evaluate_hypothesis_against_witness_bank(
                "SynthSpine", _dynamic_pred_periodic_valuation_decay, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_sp["minimal_failure"], ("z_pos_high_glide", "SYNTH_SPINE_Z"))

            r_p2 = evaluate_hypothesis_against_witness_bank(
                "SynthPos2", _dynamic_pred_pos_2term_valuation_syracuse, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_p2["minimal_failure"], ("z_pos_high_glide", "SYNTH_POS2_3"))

            r_2t = evaluate_hypothesis_against_witness_bank(
                "SynthTwoTerm", _dynamic_pred_glide_laurent_2term_syracuse, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_2t["minimal_failure"], ("z_pos_high_glide", "SYNTH_REBOUND_13"))

            r_53 = evaluate_hypothesis_against_witness_bank(
                "SynthOddPow3", _dynamic_pred_cousin_diamond2_omits_odd_pow3_cone, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_53["minimal_failure"], ("z_pos_high_glide", "SYNTH_ODD_POW3_53"))

            r_m1 = evaluate_hypothesis_against_witness_bank(
                "SynthM1Ant", _dynamic_pred_antipodal_prime_without_z_integrality, ("m1_q2_pos",), fresh_bank
            )
            self.assertEqual(r_m1["minimal_failure"], ("m1_q2_pos", "SYNTH_M1_211_13"))

            r_br = evaluate_hypothesis_against_witness_bank(
                "SynthBeukers", _dynamic_pred_beukers_rhin_const_elim_converges, ("log2_3_convergents",), fresh_bank
            )
            self.assertEqual(r_br["minimal_failure"], ("log2_3_convergents", "SYNTH_BR_N5"))

            # Domain validation guards & disk-safety on invalid kills_mechanisms
            from collatz_analysis.cs_cegar_redteam import (
                append_witness_to_bank,
                load_witness_bank,
                verify_witness_bank_ground_truth,
            )

            with self.assertRaises(ValueError):
                evaluate_hypothesis_against_witness_bank("EmptyDom", lambda _d, _e: True, (), fresh_bank)
            with self.assertRaises(ValueError):
                evaluate_hypothesis_against_witness_bank("BadDom", lambda _d, _e: True, ("bad_dom",), fresh_bank)

            clean_copy = Path(tmpdir) / "clean_copy.json"
            clean_copy.write_text(default_witness_bank_path().read_text(encoding="utf-8"), encoding="utf-8")
            before_zpos_len = len(load_witness_bank(clean_copy)["domains"]["z_pos_high_glide"])
            self.assertGreaterEqual(before_zpos_len, 14)
            with self.assertRaises(ValueError):
                append_witness_to_bank(
                    "z_pos_high_glide",
                    {"witness_id": "BAD_EMPTY_KILLS", "seed": 5, "kills_mechanisms": []},
                    bank_path=clean_copy,
                )
            # Disk copy remains loadable and uncorrupted after rejected append
            self.assertEqual(len(load_witness_bank(clean_copy)["domains"]["z_pos_high_glide"]), before_zpos_len)

            # Corrupting v3_seed_plus_1, x1, m_blocks, carry, claimless entries, or unknown keys fails ground-truth
            corrupt_data = json.loads(default_witness_bank_path().read_text(encoding="utf-8"))
            corrupt_data["domains"]["z_pos_high_glide"][2]["v3_seed_plus_1"] = 999999
            corrupt_data["domains"]["z_pos_high_glide"].append(
                {"witness_id": "CLAIMLESS_ZPOS", "seed": 5, "kills_mechanisms": ["none"]}
            )
            corrupt_data["domains"]["z_pos_high_glide"].append(
                {
                    "witness_id": "UNKNOWN_KEY_ZPOS",
                    "seed": 8,
                    "next_compressed": 4,
                    "unverified_extra_field": 123,
                    "kills_mechanisms": ["none"],
                }
            )
            corrupt_data["domains"]["m1_q2_pos"][2]["x1"] = "999999/13"
            corrupt_data["domains"]["m1_q2_pos"][8]["m_blocks"] = 999999
            corrupt_data["domains"]["m2_z_neg"][2]["carry"] = 999999
            corrupt_path = Path(tmpdir) / "corrupt_gt.json"
            corrupt_path.write_text(json.dumps(corrupt_data), encoding="utf-8")
            gt_bad = verify_witness_bank_ground_truth(corrupt_path)
            self.assertFalse(gt_bad["all_witnesses_ground_truth_verified"])
            for expected_failed_id in (
                "ZPOS_EVEN_PEAK_8_TO_4_V3_WIPEOUT",
                "CLAIMLESS_ZPOS",
                "UNKNOWN_KEY_ZPOS",
                "M1_251_OVER_13_POTENTIAL",
                "M1_211_OVER_13_ONE_BLOCK_D13",
                "M2_NEG17_NONUNIT_11CYCLE",
            ):
                self.assertIn(expected_failed_id, gt_bad["failed_witness_ids"])

    def test_wave5_zero_pii_and_lean4_zero_custom_axioms(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        win_users_token = "Us" + "ers" + "\\"
        win_users_fwd = "Us" + "ers/"
        unix_home_prefix = "/" + "home" + "/"
        win_drive_bs = "C:" + "\\"
        win_drive_fs = "C:" + "/"
        audited_file_count = 0
        for fpath in sorted(pkg_dir.rglob("*")):
            if ".lake" in fpath.parts or "__pycache__" in fpath.parts or not fpath.is_file():
                continue
            if fpath.suffix not in (".py", ".lean", ".md", ".json", ".c"):
                continue
            audited_file_count += 1
            txt = fpath.read_text(encoding="utf-8")
            rel = str(fpath.relative_to(pkg_dir))
            self.assertNotIn(win_users_token, txt, f"PII path token in {rel}")
            self.assertNotIn(win_users_fwd, txt, f"PII path token in {rel}")
            self.assertNotIn(unix_home_prefix, txt, f"PII path token in {rel}")
            self.assertNotIn(win_drive_bs, txt, f"Drive path token in {rel}")
            self.assertNotIn(win_drive_fs, txt, f"Drive path token in {rel}")
        self.assertGreaterEqual(audited_file_count, 75)

        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 54)
        self.assertGreaterEqual(res["theorems_audited"], 1517)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 547)
        self.assertTrue(any(Path(p).name == "Wave5WholeSpace.lean" for p in res["lean_files"]))
        ax_map = res["axioms_by_theorem"]
        w5_theorems = (
            "nat_valued_preimage_weight_impossibility",
            "preimage_superharmonic_rational_eliminates_all_cycles",
            "strictly_contractive_bounded_preimage_weight_implies_collatz_standard",
            "berg_meinardus_periodic_valuation_weight_impossibility",
            "all_dim_coord_monotone_non_triangular_impossibility",
            "cousin_diamond2_phi_strict_descent",
            "cousin_diamond2_global_convergence",
            "cousinDiamond2StepInt_ofNat_eq",
            "cousin_diamond2_unbounded_glide_and_mod_barrier",
            "cousin_diamond2_single_laurent_monomial_impossibility",
            "cousin_diamond2_counter_model_separation",
            "two_term_valuation_sum_survives_w4_witnesses_yet_fails_syracuse",
            "syracuse_multiterm_laurent_valuation_impossibility",
            "preimage_weight_induces_strict_syracuse_lyapunov",
            "berg_meinardus_reciprocal_multiterm_laurent_impossibility",
            "broxSpiralCarry_eq_affineCarry_universal",
            "m_block_brox_resultant_and_quotient_locks",
            "m_block_cycle_induces_brox_quotients",
            "one_block_even_even_impossibility",
            "one_block_antipodal_order_divisor_exclusion",
            "one_block_antipodal_prime_instances_and_m1_separation",
            "exactBackwardQuotient_one_ray_step_law",
            "one_generator_q_pos_always_first_hit",
            "mod373248_ray_dyadic_pinning_and_triadic_bijection",
            "one_generator_length_le_seven_never_surviving_mod373248",
            "collatz_standard_iff_mod373248_unique_first_hit_len_ge_eight",
            "pi2_skolem_box_equivalence_and_cousin_polynomial_stopping_bound",
        )
        for thm in w5_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )
        # Verify literally []-axiom ground/separation theorems and choice-free theorems
        self.assertEqual(ax_map["cousin_diamond2_counter_model_separation"], [])
        self.assertEqual(ax_map["two_term_valuation_sum_survives_w4_witnesses_yet_fails_syracuse"], [])
        self.assertEqual(ax_map["survivingMod512Bool_nine_gt_seven_weight_grid"], [])
        for choice_free_thm in (
            "nat_valued_preimage_weight_impossibility",
            "cousin_diamond2_single_laurent_monomial_impossibility",
            "broxSpiralCarry_eq_affineCarry_universal",
            "m_block_brox_resultant_and_quotient_locks",
            "m_block_cycle_induces_brox_quotients",
            "one_block_even_even_impossibility",
        ):
            self.assertNotIn("Classical.choice", ax_map[choice_free_thm])
        # Verify no Wave5 docstring falsely claims (`[]` axioms) on a non-empty-axiom theorem
        w5_src = (pkg_dir / "CollatzFormal/Wave5WholeSpace.lean").read_text(encoding="utf-8")
        for doc, thm_name in re.findall(r"/--\s*(.*?)\s*-/\s*theorem\s+([A-Za-z0-9_']+)\b", w5_src, flags=re.S):
            if "`[]` axioms" in doc:
                self.assertEqual(ax_map.get(thm_name), [], f"False []-axiom docstring on {thm_name}")

    def test_cli_summary_and_trajectory_include_wave5_loop(self) -> None:
        import contextlib
        import io
        from collatz_analysis.cli import main as cli_main

        # 1. Trajectory mode boundary (n = 1) and nontrivial excursion (n = 27)
        buf_t1 = io.StringIO()
        with contextlib.redirect_stdout(buf_t1):
            rc_t1 = cli_main(["--trajectory", "1"])
        self.assertEqual(rc_t1, 0)
        self.assertIn("=== Trajectory Analysis for n = 1 ===", buf_t1.getvalue())
        self.assertIn("Total stopping time sigma_inf: 0", buf_t1.getvalue())

        buf_t27 = io.StringIO()
        with contextlib.redirect_stdout(buf_t27):
            rc_t27 = cli_main(["--trajectory", "27"])
        self.assertEqual(rc_t27, 0)
        self.assertIn("=== Trajectory Analysis for n = 27 ===", buf_t27.getvalue())
        self.assertIn("Total stopping time sigma_inf: 70", buf_t27.getvalue())

        # 2. Boundary error paths on non-positive trajectory / dp-depth & conflicting CLI flags
        for bad_n in ("0", "-5"):
            with self.assertRaises(ValueError):
                with contextlib.redirect_stdout(io.StringIO()):
                    cli_main(["--trajectory", bad_n])
        with self.assertRaises(ValueError):
            with contextlib.redirect_stdout(io.StringIO()):
                cli_main(["--summary", "--dp-depth", "0"])
        for bad_argv in (
            ["--summary", "--trajectory", "27"],
            ["--trajectory", "27", "--dp-depth", "50"],
            ["--trajectory", "27", "--full-m95"],
            ["--unknown-flag"],
        ):
            with self.assertRaises(SystemExit) as cm:
                with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                    cli_main(bad_argv)
            self.assertEqual(cm.exception.code, 2)

        # 3. Full --summary run includes both Wave 4 and Wave 5 Whole-Space Proof Loop sections
        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertEqual(out.count("Depth k =  50:"), 1)
        self.assertIn("[Wave 4 Whole-Space Proof Loop]", out)
        self.assertIn("[Wave 5 Whole-Space Proof Loop]", out)
        self.assertIn(
            "u-gate=True, ground-truth=True, verdict=REDTEAM-PASSED",
            out,
        )
        self.assertIn(
            "A=True, T_diamond2=True (1-term=0), 2-term/non-tri=True",
            out,
        )
        self.assertIn(
            "2D/m-blk=True, antipodal=True (28 primes<300), q-ray/|u|>=8/Pi2=True",
            out,
        )
        self.assertLess(
            out.index("[Wave 4 Whole-Space Proof Loop]"),
            out.index("[Wave 5 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 5 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        # 4. Verify lean_available == False fallback output and non-zero exit code on failed gates
        from unittest import mock

        buf_nolean = io.StringIO()
        with _fast_unrelated_cli_theorems(), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), contextlib.redirect_stdout(buf_nolean):
            rc_nolean = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_nolean, 0)
        self.assertIn(
            "Lean 4 toolchain not found on PATH / ~/.elan/bin (static hygiene clean: True)",
            buf_nolean.getvalue(),
        )

        failed_w5 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 41,
            "witness_bank_falsified_count": 12,
            "witness_bank_ground_truth_verified": True,
            "front_a_preimage_superharmonicity": {"barrier_verified": True},
            "front_b_cousin_diamond2_and_cones": {
                "cousin_diamond2_global_descent_verified": True,
                "cousin_diamond2_syracuse_witnesses_verified": False,
                "cousin_diamond2_single_laurent_impossible_verified": True,
                "cousin_diamond2_single_laurent_survivors": 0,
                "cousin_diamond2_countermodels_verified": True,
                "two_term_w4_trap_and_rebound_falsifier_verified": True,
                "non_triangular_sandwich_collapse_verified": True,
            },
            "front_c_beukers_rhin_and_resultants": {
                "beukers_rhin_explosion_verified": True,
                "beukers_rhin_series_cross_verified": False,
                "mblock_resultant_identities_verified": True,
                "one_block_even_even_impossible_verified": True,
                "antipodal_primes_and_m1_separation_verified": True,
                "antipodal_prime_count_lt_300": 28,
            },
            "front_d_coupled_q_rays_and_pi2": {
                "q_ray_affine_and_382_per_729_verified": True,
                "q_pos_universal_first_hit_verified": True,
                "length_le_7_mod373248_disjoint_verified": True,
                "pi2_skolem_box_and_cousin_poly_bound_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave5_whole_space_campaign",
            return_value=failed_w5,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("T_diamond2=False", buf_fail.getvalue())
        self.assertIn("2D/m-blk=False", buf_fail.getvalue())


class TestWave6WholeSpaceCampaign(unittest.TestCase):
    def test_wave6_campaign_all_four_fronts_full_suite_and_witness_bank(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w6_front_a_coupled_core_preimage_barrier,
            audit_w6_front_b_zero_diag_block_return_and_cousin_diamond3,
            audit_w6_front_c_laurent_determinants_and_2block_locks,
            audit_w6_front_d_cross_ray_disjointness_and_prefix_covering,
            load_witness_bank,
            run_wave6_whole_space_campaign,
        )

        for exported_sym in (
            "is_diamond3_cone4",
            "cousin_diamond3_step_int",
            "cousin_diamond3_step_q6",
            "cousin_diamond3_block_return",
            "spiral_block_return_int",
            "audit_w6_front_a_coupled_core_preimage_barrier",
            "audit_w6_front_b_zero_diag_block_return_and_cousin_diamond3",
            "audit_w6_front_c_laurent_determinants_and_2block_locks",
            "audit_w6_front_d_cross_ray_disjointness_and_prefix_covering",
            "run_wave6_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 17)

        w6 = run_wave6_whole_space_campaign()
        self.assertTrue(w6["passed"])
        self.assertEqual(w6["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w6["universality_gate_passed"])
        self.assertTrue(w6["witness_bank_ground_truth_verified"])
        self.assertGreaterEqual(w6["witness_bank_total_entries"], 47)
        self.assertGreaterEqual(w6["witness_bank_falsified_count"], 16)

        fa = audit_w6_front_a_coupled_core_preimage_barrier()
        self.assertTrue(fa["coupled_core_spine_sum_lt_1e_3"])
        self.assertTrue(fa["coupled_core_survives_17_97_169_fails_7_verified"])
        self.assertEqual(fa["effective_degree_cone_survivors"], 0)
        self.assertTrue(fa["coupled_core_rational_barrier_verified"])

        fb = audit_w6_front_b_zero_diag_block_return_and_cousin_diamond3()
        self.assertTrue(fb["zero_diag_r1_sub6_barrier_verified"])
        self.assertTrue(fb["spiral_r_block_unbounded_climb_verified"])
        self.assertTrue(fb["spiral_mod4_eq1_matches_syracuse_verified"])
        self.assertTrue(fb["cousin_diamond3_outside_cone4_descent_verified"])
        self.assertTrue(fb["cousin_diamond3_phi2_jump_at_169_verified"])
        self.assertTrue(fb["cousin_diamond3_cone4_exact_return_verified"])
        self.assertTrue(fb["cousin_diamond3_matches_4_laurent_families_verified"])
        self.assertTrue(fb["cousin_diamond3_countermodels_verified"])

        fc = audit_w6_front_c_laurent_determinants_and_2block_locks()
        self.assertTrue(fc["laurent_det_dip_explosion_and_scaling_verified"])
        self.assertTrue(fc["laurent_resonant_divisibility_verified"])
        self.assertTrue(fc["twoblock_equal_even_lock_and_cone_exclusion_verified"])

        fd = audit_w6_front_d_cross_ray_disjointness_and_prefix_covering()
        self.assertTrue(fd["q0_loop_collision_sharp_at_184111_verified"])
        self.assertTrue(fd["q_pos_cross_ray_disjointness_verified"])
        self.assertTrue(fd["mod512_prefix_partition_11_plus_16_eq_27_verified"])
        self.assertTrue(fd["mod512_uniform_fibers_L10_to_L12_verified"])
        self.assertTrue(fd["exponential_q_sparsity_and_bounded_noncovering_verified"])

    def test_wave6_boundary_guards_synthetic_predicates_and_ground_truth_corruption(self) -> None:
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_coupled_core_preimage_syracuse,
            _dynamic_pred_fixed_grid_laurent_extrapolation,
            _dynamic_pred_phi2_on_cousin_diamond3,
            _dynamic_pred_q0_ray_injectivity_without_first_hit,
            _dynamic_pred_spiral_2block_monotone,
            _solve_laurent_2log_interpolation_det,
            cousin_diamond2_phi,
            cousin_diamond3_block_return,
            cousin_diamond3_step_int,
            cousin_diamond3_step_q6,
            default_witness_bank_path,
            evaluate_hypothesis_against_witness_bank,
            is_diamond3_cone4,
            spiral_block_return_int,
            verify_witness_bank_ground_truth,
        )

        # 1. Explicit boundary & error-path ValueError guards (including bool-as-int rejection)
        for bad_bool in (False, True):
            with self.assertRaises(ValueError):
                is_diamond3_cone4(bad_bool)
            with self.assertRaises(ValueError):
                cousin_diamond3_step_int(bad_bool)
            with self.assertRaises(ValueError):
                cousin_diamond3_step_int(7, q=bad_bool)
            with self.assertRaises(ValueError):
                cousin_diamond3_step_q6(bad_bool)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond3_block_return(bad_bool)
            with self.assertRaises(ValueError):
                spiral_block_return_int(bad_bool)
            with self.assertRaises(ValueError):
                _solve_laurent_2log_interpolation_det(bad_bool, 8, 2, 2, 2, 2)
        for bad_q in (0, -3, 2, 4):
            with self.assertRaises(ValueError):
                cousin_diamond3_step_int(7, q=bad_q)
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond3_step_q6(bad_frac)
        for bad_x in (0, -1, -5):
            with self.assertRaises(ValueError):
                cousin_diamond3_block_return(bad_x)
        for bad_odd in (0, -1, -3, 2, 4, 18):
            with self.assertRaises(ValueError):
                spiral_block_return_int(bad_odd)
        with self.assertRaises(ValueError):
            _solve_laurent_2log_interpolation_det(0, 8, 2, 2, 2, 2)
        with self.assertRaises(ValueError):
            _solve_laurent_2log_interpolation_det(5, 0, 2, 2, 2, 2)
        with self.assertRaises(ValueError):
            _solve_laurent_2log_interpolation_det(5, 8, 0, 2, 2, 2)
        with self.assertRaises(ValueError):
            _solve_laurent_2log_interpolation_det(5, 8, 3, 3, 4, 2)
        with self.assertRaises(ValueError):
            _solve_laurent_2log_interpolation_det(5, 8, 2, 2, 2, 2, prec=20)

        # 2. Boundary & threshold checks (x = 41 < 169 vs x = 169, x = 2 vs x = 20, U = 1 resonant collapse)
        self.assertFalse(is_diamond3_cone4(41))  # 3*41 + 5 = 128 = 2^7, but x < 169
        self.assertTrue(is_diamond3_cone4(169))  # 3*169 + 5 = 512 = 2^9
        self.assertEqual(cousin_diamond3_step_int(0), 0)
        self.assertEqual(cousin_diamond3_step_int(1), 2)
        self.assertEqual(cousin_diamond3_step_int(2), 1)
        self.assertEqual(cousin_diamond3_step_int(20), 2)
        self.assertEqual(cousin_diamond3_step_q6(Fraction(20, 1)), Fraction(2, 1))
        self.assertEqual(cousin_diamond3_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond3_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond3_block_return(169), (13, 1))
        self.assertEqual(spiral_block_return_int(1), 1)
        self.assertEqual(spiral_block_return_int(1019), 1147)
        self.assertEqual(spiral_block_return_int(1147), 1291)
        big = (1 << 260) - 1
        self.assertFalse(is_diamond3_cone4(big))
        self.assertLess(cousin_diamond2_phi(cousin_diamond3_step_int(big)), cousin_diamond2_phi(big))

        # U = 1 (u = 0) resonant determinant collapse at (W=1, K=1, R=2, S=2, T=4, U=1) & (3, 5, 6, 4, 24, 1)
        det_u1_res = _solve_laurent_2log_interpolation_det(1, 1, 2, 2, 4, 1)
        self.assertEqual(det_u1_res["det_int"], 0)
        self.assertFalse(det_u1_res["det_nonzero"])
        self.assertEqual(det_u1_res["homog_formula_diff"], 0.0)
        det_u1_35 = _solve_laurent_2log_interpolation_det(3, 5, 6, 4, 24, 1)
        self.assertEqual(det_u1_35["det_int"], 0)
        self.assertFalse(det_u1_35["det_nonzero"])
        self.assertEqual(det_u1_35["homog_formula_diff"], 0.0)
        det_4x4_58 = _solve_laurent_2log_interpolation_det(5, 8, 2, 2, 2, 2)
        self.assertEqual(det_4x4_58["det_int"], 8)
        self.assertTrue(det_4x4_58["det_nonzero"])
        det_4x4_mod_only = _solve_laurent_2log_interpolation_det(5, 8, 2, 2, 2, 2, exact_int=False)
        self.assertIsNone(det_4x4_mod_only["det_int"])
        self.assertTrue(det_4x4_mod_only["det_nonzero"])
        det_306_scaled = _solve_laurent_2log_interpolation_det(306, 485, 10, 10, 20, 5)
        self.assertIsNone(det_306_scaled["det_int"])
        self.assertTrue(det_306_scaled["det_nonzero"])
        self.assertLess(det_306_scaled["det_m0_log2"], -660.0)
        self.assertLess(det_306_scaled["homog_formula_diff"], 1e-8)

        # Ledger sync & load_witness_bank metadata validation
        from collatz_analysis.cs_cegar_redteam import load_witness_bank

        pkg_dir_local = Path(__file__).resolve().parent.parent
        ledger_txt = (pkg_dir_local / "PROOF_SPACE_LEDGER.md").read_text(encoding="utf-8")
        live_bank = load_witness_bank()
        by_hid = {rec["hypothesis_id"]: rec for rec in live_bank["falsified_hypotheses"]}
        self.assertEqual(
            by_hid["W6_H2B_SPIRAL_BLOCK_RETURN_LAURENT_AND_MONOTONE_RANKINGS"]["branch"],
            "P5.5",
        )
        for rec in live_bank["falsified_hypotheses"]:
            br = rec["branch"]
            if "." in br:
                self.assertIn(f"| `{br}` |", ledger_txt)
            else:
                self.assertIn(f"Branch {br}", ledger_txt)

        # 3. Dynamic predicates catch brand-new synthetic witness IDs without hardcoded ID lookup
        with tempfile.TemporaryDirectory() as tmpdir:
            fresh_bank = Path(tmpdir) / "fresh_w6_bank.json"
            base = json.loads(default_witness_bank_path().read_text(encoding="utf-8"))
            base["falsified_hypotheses"] = []
            base["domains"]["z_pos_high_glide"] = [
                {"witness_id": "SYNTH_MERSENNE_7", "seed": 7, "kills_mechanisms": ["test"]},
                {"witness_id": "SYNTH_CONE4_681", "seed": 681, "kills_mechanisms": ["test"]},
                {"witness_id": "SYNTH_SPIRAL_1019", "seed": 1019, "kills_mechanisms": ["test"]},
                {
                    "witness_id": "SYNTH_LOOP_5",
                    "seed": 5,
                    "core_word": [1],
                    "loop_core_word": [1, 0, 1],
                    "kills_mechanisms": ["test"],
                },
            ]
            base["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_LAURENT_GRID",
                    "laurent_grid": [6, 6, 12, 3],
                    "low_W": 12,
                    "low_K": 19,
                    "high_W": 41,
                    "high_K": 65,
                    "kills_mechanisms": ["test"],
                }
            ]
            fresh_bank.write_text(json.dumps(base), encoding="utf-8")

            r_cc = evaluate_hypothesis_against_witness_bank(
                "SynthCC", _dynamic_pred_coupled_core_preimage_syracuse, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_cc["minimal_failure"], ("z_pos_high_glide", "SYNTH_MERSENNE_7"))

            r_d3 = evaluate_hypothesis_against_witness_bank(
                "SynthD3", _dynamic_pred_phi2_on_cousin_diamond3, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_d3["minimal_failure"], ("z_pos_high_glide", "SYNTH_CONE4_681"))

            r_sp = evaluate_hypothesis_against_witness_bank(
                "SynthSp", _dynamic_pred_spiral_2block_monotone, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_sp["minimal_failure"], ("z_pos_high_glide", "SYNTH_SPIRAL_1019"))

            r_q0 = evaluate_hypothesis_against_witness_bank(
                "SynthQ0", _dynamic_pred_q0_ray_injectivity_without_first_hit, ("z_pos_high_glide",), fresh_bank
            )
            self.assertEqual(r_q0["minimal_failure"], ("z_pos_high_glide", "SYNTH_LOOP_5"))

            r_lg = evaluate_hypothesis_against_witness_bank(
                "SynthLG", _dynamic_pred_fixed_grid_laurent_extrapolation, ("log2_3_convergents",), fresh_bank
            )
            self.assertEqual(r_lg["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_GRID"))

            # 4. Corrupting each Wave 6 ground-truth schema field fails verify_witness_bank_ground_truth
            corrupt = json.loads(default_witness_bank_path().read_text(encoding="utf-8"))
            for e in corrupt["domains"]["z_pos_high_glide"]:
                if e["witness_id"] == "ZPOS_SPINE_DYADIC_JUMP_169_TO_127":
                    e["cousin_diamond3_steps_to_1"] = 999
                elif e["witness_id"] == "ZPOS_SPIRAL_2BLOCK_1019_CLIMB":
                    e["spiral_block_2_next"] = 999
                elif e["witness_id"] == "ZPOS_RAY_Q0_LOOP_COLLISION_184111":
                    e["loop_core_word"] = [1, 1]
            for e in corrupt["domains"]["m1_q2_pos"]:
                if e["witness_id"] == "M1_COUSIN_DIAMOND3_1_OVER_7":
                    e["orbit"][1] = "99/7"
            for e in corrupt["domains"]["m3_supercritical"]:
                if e["witness_id"] == "M3_COUSIN_DIAMOND3_7X1_CYCLE5":
                    e["orbit"][1] = 999
            for e in corrupt["domains"]["log2_3_convergents"]:
                if e["witness_id"] == "LAURENT_DET_6X6_12X3_W12_DIP_AND_W41_EXPLOSION":
                    e["high_det_m0_log2"] = -999.0
            corrupt_path = Path(tmpdir) / "corrupt_w6.json"
            corrupt_path.write_text(json.dumps(corrupt), encoding="utf-8")
            gt_bad = verify_witness_bank_ground_truth(corrupt_path)
            self.assertFalse(gt_bad["all_witnesses_ground_truth_verified"])
            for expected_id in (
                "ZPOS_SPINE_DYADIC_JUMP_169_TO_127",
                "ZPOS_SPIRAL_2BLOCK_1019_CLIMB",
                "ZPOS_RAY_Q0_LOOP_COLLISION_184111",
                "M1_COUSIN_DIAMOND3_1_OVER_7",
                "M3_COUSIN_DIAMOND3_7X1_CYCLE5",
                "LAURENT_DET_6X6_12X3_W12_DIP_AND_W41_EXPLOSION",
            ):
                self.assertIn(expected_id, gt_bad["failed_witness_ids"])

            # 5. Schema validation rejects invalid status, invalid branch, or blank kills_mechanisms
            for mut_kind in ("bad_status", "bad_branch", "blank_kill"):
                bad_schema = json.loads(default_witness_bank_path().read_text(encoding="utf-8"))
                if mut_kind == "bad_status":
                    bad_schema["falsified_hypotheses"][-1]["status"] = "OPEN"
                elif mut_kind == "bad_branch":
                    bad_schema["falsified_hypotheses"][-1]["branch"] = "P9.1"
                else:
                    bad_schema["domains"]["z_pos_high_glide"][0]["kills_mechanisms"] = ["   "]
                bad_p = Path(tmpdir) / f"{mut_kind}.json"
                bad_p.write_text(json.dumps(bad_schema), encoding="utf-8")
                with self.assertRaises(ValueError):
                    load_witness_bank(bad_p)

    def test_wave6_lean4_zero_custom_axioms_and_docstring_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 55)
        self.assertGreaterEqual(res["theorems_audited"], 1593)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 550)
        self.assertTrue(any(Path(p).name == "Wave6WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w6_theorems = (
            "coupled_core_weight_survives_spine_and_17_yet_fails_mersenne",
            "spine_bounded_ratio_preimage_impossibility",
            "berg_meinardus_coupled_core_rational_weight_impossibility",
            "sub6_upper_tri_2d_forces_zero_diag_B0",
            "zero_diag_upper_tri_2d_r1_sub6_impossibility",
            "zero_top_left_breaks_left_context_monotonicity_2d",
            "bipartite_zero_diag_swap_r1_impossibility_all_dim",
            "antidiag_swap_2d_r1_impossibility",
            "spiral_block_return_unbounded_climb",
            "three_family_multiterm_laurent_obstruction",
            "spiral_block_return_multiterm_laurent_impossibility",
            "cousinDiamond3StepInt_ofNat_eq",
            "cousin_diamond3_outside_cone4_strict_descent",
            "pow9_succ_add_seven_ne_pow2",
            "cousin_diamond3_cone4_reaches_one_exact",
            "cousin_diamond3_global_convergence",
            "cousin_diamond3_multiterm_laurent_impossibility",
            "cousin_diamond3_counter_model_separation",
            "laurent_interp_2x2_5_8_and_3x3_determinant_cert",
            "laurent_interp_resonant_row_collapse_and_gap_divisibility",
            "m_block_antipodal_shared_mersenne_parity_and_mod3_lock",
            "two_block_shared_mersenne_propagation_and_equal_even_exclusion",
            "first_hit_ray_global_disjointness_and_q0_necessity",
            "mod512_surviving_prefix_partition_cert",
            "exactBackwardQuotient_mod512_eq_coreWordMod512",
            "mod512_surviving_prefix_uniform_fibers",
            "survivingMod512Bool_nine_prefix_head_two_true_grid",
            "surviving_mod512_nine_prefix_auto_weight_and_characterization",
            "bounded_length_ray_exponential_sparsity_and_noncovering",
            "bounded_length_ray_logarithmic_counting_zero_density",
        )
        for thm in w6_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(ax_map["cousin_diamond3_counter_model_separation"], [])
        self.assertEqual(ax_map["laurent_interp_2x2_5_8_and_3x3_determinant_cert"], [])
        self.assertEqual(ax_map["survivingMod512Bool_nine_prefix_head_two_true_grid"], [])
        for choice_free_thm in (
            "zero_top_left_breaks_left_context_monotonicity_2d",
            "mod512_surviving_prefix_partition_cert",
            "laurent_interp_resonant_row_collapse_and_gap_divisibility",
            "pow9_succ_add_seven_ne_pow2",
        ):
            self.assertNotIn("Classical.choice", ax_map[choice_free_thm])

        w6_src = (pkg_dir / "CollatzFormal/Wave6WholeSpace.lean").read_text(encoding="utf-8")
        for doc, thm_name in re.findall(r"/--\s*(.*?)\s*-/\s*theorem\s+([A-Za-z0-9_']+)\b", w6_src, flags=re.S):
            if "`[]` axioms" in doc:
                self.assertEqual(ax_map.get(thm_name), [], f"False []-axiom docstring on {thm_name}")
            if "choice-free" in doc:
                self.assertNotIn("Classical.choice", ax_map.get(thm_name, []), f"False choice-free docstring on {thm_name}")
        for thm_ref in re.findall(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms\)", w6_src, flags=re.I):
            self.assertEqual(ax_map.get(thm_ref), [], f"False []-axiom header/comment claim on {thm_ref}")
        self.assertNotIn("(`[]` Axioms)", w6_src)

    def test_cli_summary_includes_wave6_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 6 Whole-Space Proof Loop]", out)
        self.assertIn("A=True (deg-surv=0), zero-diag/spiral=True, T_diamond3=True", out)
        self.assertIn("Laurent=True, 2-blk-lock=True, rays/11+16/sparse=True", out)
        self.assertLess(
            out.index("[Wave 5 Whole-Space Proof Loop]"),
            out.index("[Wave 6 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 6 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w6 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 47,
            "witness_bank_falsified_count": 16,
            "witness_bank_ground_truth_verified": True,
            "front_a_coupled_core_preimage": {
                "coupled_core_rational_barrier_verified": True,
                "effective_degree_cone_survivors": 0,
            },
            "front_b_zero_diag_spiral_and_diamond3": {
                "zero_diag_r1_sub6_barrier_verified": True,
                "spiral_r_block_unbounded_climb_verified": True,
                "cousin_diamond3_outside_cone4_descent_verified": False,
                "cousin_diamond3_cone4_exact_return_verified": True,
                "cousin_diamond3_matches_4_laurent_families_verified": True,
                "cousin_diamond3_countermodels_verified": True,
            },
            "front_c_laurent_and_2block_locks": {
                "laurent_det_dip_explosion_and_scaling_verified": False,
                "laurent_resonant_divisibility_verified": True,
                "twoblock_equal_even_lock_and_cone_exclusion_verified": True,
            },
            "front_d_cross_ray_and_prefix_covering": {
                "q_pos_cross_ray_disjointness_verified": True,
                "mod512_prefix_partition_11_plus_16_eq_27_verified": True,
                "mod512_uniform_fibers_L10_to_L12_verified": True,
                "exponential_q_sparsity_and_bounded_noncovering_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave6_whole_space_campaign",
            return_value=failed_w6,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("T_diamond3=False", buf_fail.getvalue())
        self.assertIn("Laurent=False", buf_fail.getvalue())


class TestWave7WholeSpaceCampaign(unittest.TestCase):
    """Deep unit, edge-case, corruption, and Lean 4 kernel tests for Wave 7."""

    def test_wave7_exports_witness_bank_and_all_four_fronts(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w7_front_a_laurent_bridge_and_common_order_primes,
            audit_w7_front_b_binary_digit_weights_and_mahler_tauberian,
            audit_w7_front_c_hofbauer_waldmann_3d_vass_and_diamond4,
            audit_w7_front_d_markov_shift_q0_envelope_and_l2_dispersion,
            load_witness_bank,
            run_wave7_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )

        for exported_sym in (
            "binary_popcount",
            "binary_one_runs",
            "binary_alt_transitions",
            "binary_digit_signature6",
            "is_diamond4_cone5",
            "cousin_diamond4_step_int",
            "cousin_diamond4_step_q6",
            "cousin_diamond4_block_return",
            "audit_w7_front_a_laurent_bridge_and_common_order_primes",
            "audit_w7_front_b_binary_digit_weights_and_mahler_tauberian",
            "audit_w7_front_c_hofbauer_waldmann_3d_vass_and_diamond4",
            "audit_w7_front_d_markov_shift_q0_envelope_and_l2_dispersion",
            "run_wave7_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 20)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 53)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 20)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 53)
        self.assertEqual(truth["failed_witness_ids"], ())

        w7 = run_wave7_whole_space_campaign()
        self.assertTrue(w7["passed"])
        self.assertEqual(w7["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w7["universality_gate_passed"])
        self.assertGreaterEqual(w7["witness_bank_total_entries"], 53)
        self.assertGreaterEqual(w7["witness_bank_falsified_count"], 20)

        fa = audit_w7_front_a_laurent_bridge_and_common_order_primes()
        self.assertTrue(fa["moderate_w41_cofactor_stripping_verified"])
        self.assertTrue(fa["wdilated_zero_gap_congruence_and_2x2_verified"])
        self.assertTrue(fa["one_block_common_divisor_impossible_verified"])
        self.assertEqual(fa["odd_primes_lt_300_count"], 60)
        self.assertEqual(fa["excluded_1block_primes_lt_300_count"], 60)
        self.assertTrue(fa["all_60_primes_lt_300_excluded_1block"])
        self.assertEqual(fa["coprime_order_primes_lt_6000"], (331,))
        self.assertTrue(fa["unique_coprime_prime_331_verified"])
        self.assertTrue(fa["twoblock_order_ge5_primes_verified"])
        self.assertTrue(fa["twoblock_odd_order_primes_41r_verified"])

        fb = audit_w7_front_b_binary_digit_weights_and_mahler_tauberian()
        self.assertTrue(fb["binary_digit_and_bitlength_family_verified"])
        self.assertTrue(fb["popcount_3_cancellation_on_11_and_200_verified"])
        self.assertEqual(fb["exponential_digit_entropy_survivors"], 0)
        self.assertTrue(fb["mahler_koopman_balance_and_m3_nonuniqueness_verified"])

        fc = audit_w7_front_c_hofbauer_waldmann_3d_vass_and_diamond4()
        self.assertTrue(fc["r1_sub6_2d_nontriangular_hw_cert_verified"])
        self.assertTrue(fc["r1_sub6_3d_nontriangular_hw_cert_verified"])
        self.assertTrue(fc["parikh_vass_impossibility_verified"])
        self.assertTrue(fc["lower_tri_and_omega_k_stall_verified"])
        self.assertTrue(fc["cousin_diamond4_r_block_spiral_climb_verified"])
        self.assertTrue(fc["cousin_diamond4_outside_cones45_descent_verified"])
        self.assertTrue(fc["cousin_diamond4_cone5_exact_return_verified"])
        self.assertTrue(fc["cousin_diamond4_countermodels_verified"])

        fd = audit_w7_front_d_markov_shift_q0_envelope_and_l2_dispersion()
        self.assertTrue(fd["markov_suffix_shift_recurrence_and_oddness_verified"])
        self.assertTrue(fd["q0_archimedean_two_sided_envelope_verified"])
        self.assertTrue(fd["fixed_length_injectivity_and_minimal_l2_energy_verified"])
        self.assertTrue(fd["nonmonotone_l12_below_l10_min_leaf_verified"])

    def test_wave7_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_all_odd_primes_have_common_order_ge2,
            _dynamic_pred_binary_digit_sig_distinguishes_preimages,
            _dynamic_pred_moderate_w_laurent_kills_cubic_gap,
            _dynamic_pred_phi2_on_cousin_diamond4_cone5,
            _dynamic_pred_q0_min_leaf_monotone_in_core_length,
            _mult_order_mod_prime,
            _solve_laurent_perturbed_cubic_gap_det,
            binary_alt_transitions,
            binary_digit_signature6,
            binary_one_runs,
            binary_popcount,
            cousin_diamond4_block_return,
            cousin_diamond4_step_int,
            cousin_diamond4_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond4_cone5,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # Boundary values 0, 1, 2 for binary digit primitives
        self.assertEqual(binary_popcount(0), 0)
        self.assertEqual(binary_one_runs(0), 0)
        self.assertEqual(binary_alt_transitions(0), 0)
        self.assertEqual(binary_alt_transitions(1), 0)
        self.assertEqual(binary_digit_signature6(0), (0, 0, 0, 1, 1, 0))
        self.assertEqual(binary_digit_signature6(200), (3, 2, 3, 4, 3, 4))
        self.assertEqual(binary_digit_signature6(400), (3, 2, 3, 4, 3, 4))
        self.assertEqual(binary_digit_signature6(133), (3, 3, 4, 3, 2, 3))

        for bad in (-1, True, False, 1.5, "10"):
            for fn in (binary_popcount, binary_one_runs, binary_alt_transitions, binary_digit_signature6):
                with self.assertRaises(ValueError):
                    fn(bad)  # type: ignore[arg-type]

        # Threshold & error checks for T_diamond4 and Cone 5
        self.assertFalse(is_diamond4_cone5(25))  # 25 % 32 == 25 and 25 % 3 != 2, < 89
        self.assertFalse(is_diamond4_cone5(57))  # 57 < 89
        self.assertTrue(is_diamond4_cone5(89))   # 32 * 3 - 7 = 89 (minimal Cone 5 member)
        self.assertEqual(cousin_diamond4_step_int(89), 67)
        self.assertEqual(cousin_diamond4_step_int(1019), 1529)
        self.assertEqual(cousin_diamond4_step_int(1529), 1147)
        self.assertEqual(cousin_diamond4_step_int(1147), 1721)
        self.assertEqual(cousin_diamond4_step_int(1721), 1291)
        self.assertEqual(cousin_diamond4_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond4_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond4_block_return(169), (13, 1))   # Cone 4
        self.assertEqual(cousin_diamond4_block_return(1529), (13, 1))  # Cone 5 (a0=3)
        self.assertEqual(cousin_diamond4_block_return(89), (8, 1))     # Cone 5 (a0=2)

        for bad_x in (True, False, 2.5, "89"):
            with self.assertRaises(ValueError):
                is_diamond4_cone5(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond4_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond4_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_q in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond4_step_int(7, q=bad_q)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond4_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond4_step_q6(bad_frac)

        # Error checks for _mult_order_mod_prime and _solve_laurent_perturbed_cubic_gap_det
        self.assertEqual(_mult_order_mod_prime(2, 331), 30)
        self.assertEqual(_mult_order_mod_prime((3 * pow(2, -1, 331)) % 331, 331), 11)
        for bad_args in ((2, 2), (2, 1), (7, 7), (True, 5), (2, False)):
            with self.assertRaises(ValueError):
                _mult_order_mod_prime(*bad_args)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            _solve_laurent_perturbed_cubic_gap_det(5, 8, 2, 2, 3, 1)  # R*S != T*U

        # Synthetic witness-bank check on all 5 Wave 7 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_DIGIT_3080",
                    "seed": 2053,
                    "next_compressed": 3080,  # m_5 = 3 * 4^5 + 8
                    "even_sibling": 6160,
                    "kills_mechanisms": ["binary_digit_sig"],
                },
                {
                    "witness_id": "SYNTH_D4_CONE5_185",
                    "seed": 185,  # 2^6 * 3 - 7 -> 139 (Phi_2 jumps 60446 -> 172524)
                    "kills_mechanisms": ["phi2_on_diamond4"],
                },
                {
                    "witness_id": "SYNTH_RAY_DROP",
                    "seed": 9474989262494029914559180158261332877999850457196839609824416569371275282207997551,
                    "core_word": [1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1],
                    "shorter_l10_min_core_word": [1, 1, 1, 1, 1, 0, 1, 1, 0, 1],
                    "kills_mechanisms": ["q0_monotone_len"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_LAURENT_AND_331",
                    "W": 41,
                    "K": 65,
                    "laurent_scaled_grid": [8, 8, 16, 4],
                    "coprime_order_barrier_prime": 331,
                    "kills_mechanisms": ["moderate_w_laurent", "all_prime_gcd"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w7.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            r1 = evaluate_hypothesis_against_witness_bank(
                "SynthDigit", _dynamic_pred_binary_digit_sig_distinguishes_preimages,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(r1["minimal_failure"], ("z_pos_high_glide", "SYNTH_DIGIT_3080"))
            r2 = evaluate_hypothesis_against_witness_bank(
                "SynthD4", _dynamic_pred_phi2_on_cousin_diamond4_cone5,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(r2["minimal_failure"], ("z_pos_high_glide", "SYNTH_D4_CONE5_185"))
            r3 = evaluate_hypothesis_against_witness_bank(
                "SynthLaurent", _dynamic_pred_moderate_w_laurent_kills_cubic_gap,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(r3["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_AND_331"))
            r4 = evaluate_hypothesis_against_witness_bank(
                "SynthPrime", _dynamic_pred_all_odd_primes_have_common_order_ge2,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(r4["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_AND_331"))
            r5 = evaluate_hypothesis_against_witness_bank(
                "SynthRay", _dynamic_pred_q0_min_leaf_monotone_in_core_length,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(r5["minimal_failure"], ("z_pos_high_glide", "SYNTH_RAY_DROP"))

            # Verify ground-truth corruption detection across all 6 new Wave 7 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_BINARY_RUN_COLLISION_200", "digit_sig_target", [3, 2, 3, 4, 3, 5]),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND4_CONE5_1529_JUMP", "cousin_diamond4_steps_to_1", 12),
                ("z_pos_high_glide", "ZPOS_RAY_Q0_NONMONOTONE_LENGTH_DROP_L12", "compressed_steps_to_1", 284),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND4_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND4_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_SCALED_W41_CUBIC_GAP_AND_PRIME331_BARRIER", "ord2_mod_p", 15),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w7_all6.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 7 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_BINARY_RUN_COLLISION_200", "digit_sig_seed", [3, 3, 4, 3, 2, 4]),
                ("z_pos_high_glide", "ZPOS_RAY_Q0_NONMONOTONE_LENGTH_DROP_L12", "shorter_l10_min_core_word", [1, 1, 1, 1, 1, 0, 1, 0, 0, 1]),
                ("log2_3_convergents", "LAURENT_SCALED_W41_CUBIC_GAP_AND_PRIME331_BARRIER", "ord32_mod_p", 33),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w7_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

    def test_wave7_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 56)
        self.assertGreaterEqual(res["theorems_audited"], 1704)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 558)
        self.assertTrue(any(Path(p).name == "Wave7WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w7_theorems = (
            "pow_sub_pow_mean_value_sandwich",
            "intDet_two",
            "laurent_interp_2x2_closed_form_and_nonvanishing",
            "laurent_wdilated_zero_gap_entry_and_det_congruence",
            "laurent_gap_bridge_eliminates_1_and_2_block_cycles",
            "laurent_scaled_nonvanishing_eliminates_1_and_2_block_cycles",
            "one_block_common_divisor_impossibility",
            "one_block_common_order_prime_exclusion",
            "odd_order_primes_and_331_mult_order_cert",
            "one_block_odd_order_primes_7_19_23_31_43_47_71_73_and_331_barrier",
            "two_block_shared_mersenne_common_order_scaling_and_squeeze",
            "squeeze69_up_to_40_cert",
            "two_block_odd_order_primes_7_19_23_31_43_47_71_73_weight_41r_floor",
            "binary_digit_sig6_and_bitlength_infinite_collision_family",
            "berg_meinardus_binary_digit_sig_impossibility",
            "berg_meinardus_exponential_popcount_bitlength_impossibility",
            "berg_meinardus_coupled_digit_sig_and_bitlength_impossibility",
            "mahler_koopman_tauberian_balance_and_m3_nonuniqueness",
            "mahler_bivariate_pole_subtraction_and_half_exponent_decay",
            "r1_sub6_admits_2d_nontriangular_hofbauer_waldmann_cert",
            "r1_sub6_admits_3d_nontriangular_hofbauer_waldmann_cert",
            "all_dim_lower_triangular_hofbauer_waldmann_impossibility",
            "omega_k_affine_rule_removal_and_parikh_vass_impossibility",
            "swap_rule_parikh_vass_impossibility",
            "cousinDiamond4StepInt_ofNat_eq",
            "cousin_diamond4_outside_cones45_strict_descent",
            "cousin_diamond4_cone4_and_cone5_exact_return",
            "cousin_diamond4_global_convergence",
            "cousin_diamond4_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond4_counter_model_separation",
            "canonicalSuffixShift_append_markov_recurrence",
            "q0_leaf_two_sided_archimedean_envelope_and_l12_drop",
            "fixed_length_ray_global_injectivity_and_minimal_l2_collision_energy",
        )
        for thm in w7_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(ax_map["odd_order_primes_and_331_mult_order_cert"], [])
        self.assertEqual(ax_map["squeeze69_up_to_40_cert"], [])
        self.assertNotIn(
            "Classical.choice",
            ax_map["one_block_odd_order_primes_7_19_23_31_43_47_71_73_and_331_barrier"],
        )
        self.assertNotIn(
            "Classical.choice",
            ax_map["mahler_bivariate_pole_subtraction_and_half_exponent_decay"],
        )
        self.assertNotIn(
            "Classical.choice",
            ax_map["swap_rule_parikh_vass_impossibility"],
        )
        self.assertEqual(ax_map["r1_sub6_admits_2d_nontriangular_hofbauer_waldmann_cert"], [])
        self.assertEqual(ax_map["r1_sub6_admits_3d_nontriangular_hofbauer_waldmann_cert"], [])
        self.assertEqual(ax_map["cousin_diamond4_counter_model_separation"], [])

        w7_src = (pkg_dir / "CollatzFormal/Wave7WholeSpace.lean").read_text(encoding="utf-8")
        for doc, thm_name in re.findall(r"/--\s*(.*?)\s*-/\s*theorem\s+([A-Za-z0-9_']+)\b", w7_src, flags=re.S):
            if "`[]` axioms" in doc:
                self.assertEqual(ax_map.get(thm_name), [], f"False []-axiom docstring on {thm_name}")
            if "choice-free" in doc:
                self.assertNotIn("Classical.choice", ax_map.get(thm_name, []), f"False choice-free docstring on {thm_name}")
        for thm_ref in re.findall(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms\)", w7_src, flags=re.I):
            self.assertEqual(ax_map.get(thm_ref), [], f"False []-axiom header/comment claim on {thm_ref}")
        self.assertNotIn("(`[]` Axioms)", w7_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave7_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 7 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("2D/3D-HW=True, T_diamond4=True, Markov/L2=True", out)
        self.assertLess(
            out.index("[Wave 6 Whole-Space Proof Loop]"),
            out.index("[Wave 7 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 7 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w7 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 53,
            "witness_bank_falsified_count": 20,
            "witness_bank_ground_truth_verified": True,
            "front_a_laurent_and_prime_orders": {
                "wdilated_zero_gap_congruence_and_2x2_verified": False,
                "all_60_primes_lt_300_excluded_1block": True,
                "unique_coprime_prime_331_verified": True,
                "twoblock_order_ge5_primes_verified": True,
            },
            "front_b_binary_digits_and_mahler": {
                "binary_digit_and_bitlength_family_verified": True,
                "exponential_digit_entropy_survivors": 0,
                "mahler_koopman_balance_and_m3_nonuniqueness_verified": True,
            },
            "front_c_hw_3d_vass_and_diamond4": {
                "r1_sub6_2d_nontriangular_hw_cert_verified": False,
                "r1_sub6_3d_nontriangular_hw_cert_verified": True,
                "cousin_diamond4_r_block_spiral_climb_verified": False,
                "cousin_diamond4_outside_cones45_descent_verified": True,
                "cousin_diamond4_cone5_exact_return_verified": True,
                "cousin_diamond4_countermodels_verified": True,
            },
            "front_d_markov_shift_and_l2_energy": {
                "markov_suffix_shift_recurrence_and_oddness_verified": True,
                "q0_archimedean_two_sided_envelope_verified": True,
                "fixed_length_injectivity_and_minimal_l2_energy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave7_whole_space_campaign",
            return_value=failed_w7,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False", buf_fail.getvalue())
        self.assertIn("2D/3D-HW=False", buf_fail.getvalue())
        self.assertIn("T_diamond4=False", buf_fail.getvalue())


class TestWave8WholeSpaceCampaign(unittest.TestCase):
    """Deep unit, edge-case, corruption, and Lean 4 kernel tests for Wave 8."""

    def test_wave8_exports_witness_bank_and_all_four_fronts(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w8_front_a_srs_10_of_11_towers_and_omega_k_barriers,
            audit_w8_front_b_cyclotomic_331_and_laurent_extrapolation,
            audit_w8_front_c_ripple_carry_window_kgram_and_diamond5,
            audit_w8_front_d_cross_scale_q0_collisions_and_markov_mod6,
            load_witness_bank,
            run_wave8_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )

        for exported_sym in (
            "ripple_carry_3n1_stats",
            "binary_nonzero_window_list",
            "binary_zero_window_count",
            "trivial_loop_extension",
            "is_diamond5_cone6",
            "cousin_diamond5_step_int",
            "cousin_diamond5_step_q6",
            "cousin_diamond5_block_return",
            "audit_w8_front_a_srs_10_of_11_towers_and_omega_k_barriers",
            "audit_w8_front_b_cyclotomic_331_and_laurent_extrapolation",
            "audit_w8_front_c_ripple_carry_window_kgram_and_diamond5",
            "audit_w8_front_d_cross_scale_q0_collisions_and_markov_mod6",
            "run_wave8_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 24)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 14)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 8)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 11)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 61)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 24)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 61)
        self.assertEqual(truth["failed_witness_ids"], ())

        w8 = run_wave8_whole_space_campaign()
        self.assertTrue(w8["passed"])
        self.assertEqual(w8["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w8["universality_gate_passed"])
        self.assertGreaterEqual(w8["witness_bank_total_entries"], 61)
        self.assertGreaterEqual(w8["witness_bank_falsified_count"], 24)

        fa = audit_w8_front_a_srs_10_of_11_towers_and_omega_k_barriers()
        self.assertTrue(fa["omit_r2_10_of_11_single_2d_cert_verified"])
        self.assertTrue(fa["omit_r7_10_of_11_2level_2d_tower_verified"])
        self.assertTrue(fa["omit_r5_10_of_11_3level_2d_tower_verified"])
        self.assertTrue(fa["arts_giesl_1d_semantic_dp_verified"])
        self.assertTrue(fa["interior_pumping_and_omega_k_stall_verified"])

        fb = audit_w8_front_b_cyclotomic_331_and_laurent_extrapolation()
        self.assertEqual(
            fb["coprime_order_primes_to_1210483"],
            ((331, 30, 11), (1_210_483, 182, 2217)),
        )
        self.assertTrue(fb["exact_first_two_coprime_primes_verified"])
        self.assertTrue(fb["companion_factorizations_and_m1_cancellation_verified"])
        self.assertTrue(fb["twoblock_331_floor_99_159_verified"])
        self.assertTrue(fb["laurent_taylor_column_extrapolation_verified"])

        fc = audit_w8_front_c_ripple_carry_window_kgram_and_diamond5()
        self.assertTrue(fc["ripple_carry_cascade_mersenne_and_bernoulli_verified"])
        self.assertTrue(fc["sliding_window_kgram_family_verified"])
        self.assertTrue(fc["cousin_diamond5_outside_cones456_descent_verified"])
        self.assertTrue(fc["cousin_diamond5_cone6_return_and_spiral_verified"])
        self.assertTrue(fc["cousin_diamond5_countermodels_verified"])

        fd = audit_w8_front_d_cross_scale_q0_collisions_and_markov_mod6()
        self.assertGreater(fd["cross_scale_q0_collision_pairs_le9"], 0)
        self.assertTrue(fd["cross_scale_q0_biconditional_verified"])
        self.assertTrue(fd["multiscale_surviving_q0_nodup_verified"])
        self.assertTrue(fd["markov_bijection_and_mod6_lock_verified"])

    def test_wave8_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis import cs_forest_transfer as cft
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_331_unique_coprime_order_prime,
            _dynamic_pred_local_mod331_excludes_m1_1block,
            _dynamic_pred_phi2_on_cousin_diamond5_outside_cones45,
            _dynamic_pred_q0_cross_scale_only_single_loop_collides,
            _dynamic_pred_ripple_carry_penalty_monotonicity,
            _dynamic_pred_width5_sliding_window_distinguishes_preimages,
            _scan_coprime_order_primes_up_to,
            binary_nonzero_window_list,
            binary_zero_window_count,
            cousin_diamond5_block_return,
            cousin_diamond5_step_int,
            cousin_diamond5_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond5_cone6,
            load_witness_bank,
            ripple_carry_3n1_stats,
            trivial_loop_extension,
            verify_witness_bank_ground_truth,
        )

        # Boundary values 0, 1, 2, 341, 682, 800, 1600
        self.assertEqual(ripple_carry_3n1_stats(0), (0, 0))
        self.assertEqual(ripple_carry_3n1_stats(1), (2, 1))
        self.assertEqual(ripple_carry_3n1_stats(2), (0, 0))
        self.assertEqual(ripple_carry_3n1_stats(341), (10, 45))
        self.assertEqual(ripple_carry_3n1_stats(682), (0, 0))

        self.assertEqual(binary_nonzero_window_list(1, 0), ())
        self.assertEqual(binary_zero_window_count(1, 0), 0)
        self.assertEqual(binary_nonzero_window_list(5, 1), (1,))
        self.assertEqual(binary_zero_window_count(5, 1), 0)
        self.assertNotEqual(binary_nonzero_window_list(5, 200), binary_nonzero_window_list(5, 400))
        self.assertEqual(binary_nonzero_window_list(5, 800), binary_nonzero_window_list(5, 1600))
        self.assertEqual(binary_zero_window_count(5, 800), 1)
        self.assertEqual(binary_zero_window_count(5, 1600), 2)

        # Trivial loop extension boundary checks (single-bit core [1] and multi-loop m = 0, 1, 2)
        self.assertEqual(trivial_loop_extension((1,), 0), (1, 0, 1))
        self.assertEqual(trivial_loop_extension((1,), 1), (1, 0, 1, 0, 1))
        self.assertEqual(trivial_loop_extension((1, 1), 1), (1, 1, 0, 0, 0, 1, 0, 1))
        self.assertEqual(cft.exact_backward_quotient(1, (1, 1), 0), 3)
        self.assertEqual(
            cft.exact_backward_quotient(1, trivial_loop_extension((1, 1), 2), 0),
            3,
        )

        # Coprime-order prime scan boundary checks
        self.assertEqual(_scan_coprime_order_primes_up_to(5), ())
        self.assertEqual(_scan_coprime_order_primes_up_to(330), ())
        self.assertEqual(_scan_coprime_order_primes_up_to(331), ((331, 30, 11),))

        # Threshold & boundary checks for T_diamond5 and Cone 6
        self.assertFalse(is_diamond5_cone6(237))    # < 2285
        self.assertFalse(is_diamond5_cone6(2029))   # < 2285
        self.assertTrue(is_diamond5_cone6(2285))    # 256 * 9 - 19 (minimal Cone 6 member)
        self.assertFalse(is_diamond5_cone6(256 * 9 * 5 - 19))  # coprime23(x + 19) == 5 != 1
        self.assertEqual(cousin_diamond5_step_int(2285), 857)
        self.assertEqual(cousin_diamond5_step_int(73709), 27641)
        self.assertEqual(cousin_diamond5_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond5_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond5_block_return(2285), (11, 1))
        self.assertEqual(cousin_diamond5_block_return(73709), (16, 1))
        self.assertEqual(cousin_diamond5_block_return(1529), (13, 1))
        self.assertEqual(cousin_diamond5_block_return(3), (1, 5))

        # Verify non-integer Q_(6)^+ rationals (including 2285/7) ALWAYS avoid Cone 6
        from collatz_analysis.cs_cegar_redteam import cousin_diamond4_step_q6
        self.assertEqual(cousin_diamond5_step_q6(Fraction(2285, 7)), Fraction(3431, 7))
        cur_2285_7 = Fraction(2285, 7)
        for _ in range(10):
            cur_2285_7 = cousin_diamond5_step_q6(cur_2285_7)
        self.assertEqual(cur_2285_7, Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 89, 169, 1529, 2285, 2285 * den - 19 * den + 1):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond5_step_q6(f_q6),
                        cousin_diamond4_step_q6(f_q6),
                    )

        # Error-path validation across all Wave 8 primitives
        for bad_n in (-1, True, False, 1.5, "341"):
            with self.assertRaises(ValueError):
                ripple_carry_3n1_stats(bad_n)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                binary_nonzero_window_list(3, bad_n)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                binary_zero_window_count(3, bad_n)  # type: ignore[arg-type]
        for bad_w in (0, -2, True, False, 2.5, "5"):
            with self.assertRaises(ValueError):
                binary_nonzero_window_list(bad_w, 10)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                binary_zero_window_count(bad_w, 10)  # type: ignore[arg-type]
        for bad_u in ((), (0, 1), (1, 0), (1, 2, 1)):
            with self.assertRaises(ValueError):
                trivial_loop_extension(bad_u, 0)
        for bad_m in (-1, True, False, 1.5):
            with self.assertRaises(ValueError):
                trivial_loop_extension((1, 1), bad_m)  # type: ignore[arg-type]
        for bad_max_p in (4, 0, -5, True, False, 5.5):
            with self.assertRaises(ValueError):
                _scan_coprime_order_primes_up_to(bad_max_p)  # type: ignore[arg-type]
        for bad_x in (True, False, 2.5, "2285"):
            with self.assertRaises(ValueError):
                is_diamond5_cone6(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond5_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond5_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_q in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond5_step_int(7, q=bad_q)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond5_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond5_step_q6(bad_frac)

        # Synthetic witness-bank check on all 6 Wave 8 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_RIPPLE_21845",
                    "seed": 14563,
                    "next_compressed": 21845,  # (4^8 - 1)//3, % 3 == 2 -> 16 carries vs 0 at 43690
                    "kills_mechanisms": ["ripple_carry_penalty"],
                },
                {
                    "witness_id": "SYNTH_WIN5_3200",
                    "seed": 2133,
                    "next_compressed": 3200,  # 25 * 128 -> identical width-5 windows at 3200 and 6400
                    "kills_mechanisms": ["width5_window"],
                },
                {
                    "witness_id": "SYNTH_D5_CONE6_4589",
                    "seed": 4589,  # 512 * 9 - 19 -> 1721 (Phi_2 jumps upward)
                    "kills_mechanisms": ["phi2_on_diamond5"],
                },
                {
                    "witness_id": "SYNTH_MULTI_LOOP_7",
                    "seed": 7,
                    "core_word": [1, 1, 1],
                    "loop_core_word": list(trivial_loop_extension((1, 1, 1), 2)),
                    "kills_mechanisms": ["single_loop_only"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_M1_331_W33_A30",
                    "x0": "1/5",
                    "numerator": 1,
                    "denominator": 5,
                    "period_k": 63,
                    "weight_w": 33,
                    "m_blocks": 1,
                    "kills_mechanisms": ["local_mod331"],
                }
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_SECOND_COPRIME_1210483",
                    "K": 41,
                    "W": 11,
                    "gap_sign": 1,
                    "second_coprime_order_prime": 1210483,
                    "kills_mechanisms": ["unique_331"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w8.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthRipple", _dynamic_pred_ripple_carry_penalty_monotonicity,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_RIPPLE_21845"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthWin5", _dynamic_pred_width5_sliding_window_distinguishes_preimages,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_WIN5_3200"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD5", _dynamic_pred_phi2_on_cousin_diamond5_outside_cones45,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D5_CONE6_4589"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthM1_331", _dynamic_pred_local_mod331_excludes_m1_1block,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("m1_q2_pos", "SYNTH_M1_331_W33_A30"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthUnique331", _dynamic_pred_331_unique_coprime_order_prime,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("log2_3_convergents", "SYNTH_SECOND_COPRIME_1210483"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthLoop", _dynamic_pred_q0_cross_scale_only_single_loop_collides,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("z_pos_high_glide", "SYNTH_MULTI_LOOP_7"))

            # Verify primary ground-truth corruption detection across all 8 new Wave 8 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_RIPPLE_CARRY_COLLAPSE_341", "ripple_carry_idx_sum_target", 44),
                ("z_pos_high_glide", "ZPOS_SLIDING_WINDOW_COLLISION_800", "nonzero_windows_target", [16, 8, 4, 18, 25, 12, 6, 3, 2]),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND5_CONE6_2285_JUMP", "cousin_diamond5_steps_to_1", 12),
                ("z_pos_high_glide", "ZPOS_RAY_Q0_MULTI_LOOP_COLLISION_3", "loop_core_word", [1, 1, 0, 0, 1, 0, 1, 1]),
                ("m1_q2_pos", "M1_331_CANCELLATION_529_OVER_6643574255", "weight_w", 12),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND5_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND5_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "COPRIME_PRIME_1210483_AND_MOD8_SUBGROUP_BARRIER", "second_ord2_mod_p", 91),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w8_all8.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 8 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_RIPPLE_CARRY_COLLAPSE_341", "ripple_carry_count_seed", 5),
                ("z_pos_high_glide", "ZPOS_SLIDING_WINDOW_COLLISION_800", "nonzero_windows_seed", [21, 10, 5, 2, 1, 16, 8, 4, 2, 3]),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND5_CONE6_2285_JUMP", "phi_diamond2_next", 5849279),
                ("log2_3_convergents", "COPRIME_PRIME_1210483_AND_MOD8_SUBGROUP_BARRIER", "gap_mod8", 3),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w8_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

    def test_wave8_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 57)
        self.assertGreaterEqual(res["theorems_audited"], 1839)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 571)
        self.assertTrue(any(Path(p).name == "Wave8WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w8_theorems = (
            "hofbauer_waldmann_tower_implies_no_infinite_srs_chain",
            "hofbauer_waldmann_tower_acc_srsPlus",
            "all11_hofbauer_waldmann_tower_implies_collatz_standard",
            "omit_r2_10_of_11_admits_single_2d_hw_cert",
            "omit_r7_and_omit_r5_10_of_11_admit_2d_hw_towers",
            "all11_mem_or_omitted",
            "infinite_all11_srs_chain_requires_infinitely_many_r2_r5_r7",
            "arts_giesl_1d_semantic_dp_removes_dp1_rel_all_interior",
            "mixed_srs_interior_b1_and_b0_pumping_identities",
            "omega_k_coord_monotone_and_lower_tri_matrix_tower_impossibility",
            "one_block_exponents_coprime",
            "one_block_cyclotomic_companion_quotient_forcing",
            "prime_11_151_and_331_companion_cert",
            "one_block_331_companion_forcing_and_mod8_obstruction",
            "two_block_331_shared_mersenne_floor_99_159",
            "laurent_binomial_taylor_column_extrapolation_dvd",
            "bernoulli_nat_pow_step",
            "bernoulli_nat_ratio_lt",
            "ripple_carry_alternating_cascade_and_mersenne_triples",
            "berg_meinardus_nonseparable_ripple_carry_preimage_impossibility",
            "berg_meinardus_sliding_window_kgram_impossibility",
            "cousinDiamond5StepInt_ofNat_eq",
            "cousin_diamond5_outside_cones456_strict_descent",
            "cousin_diamond5_cones456_exact_return",
            "cousin_diamond5_global_convergence",
            "cousin_diamond5_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond5_q6_noninteger_avoids_cone6",
            "cousin_diamond5_counter_model_separation",
            "q0_cross_scale_leaf_collision_iff_trivial_loop",
            "multiscale_first_hit_surviving_q0_leaves_nodup",
            "canonicalSuffixShift_markov_bijection_and_mod6_lock",
        )
        for thm in w8_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        for axfree_thm in (
            "omit_r2_10_of_11_admits_single_2d_hw_cert",
            "omit_r7_and_omit_r5_10_of_11_admit_2d_hw_towers",
            "arts_giesl_1d_semantic_dp_removes_dp1_rel_all_interior",
            "prime_11_151_and_331_companion_cert",
            "cousin_diamond5_counter_model_separation",
        ):
            self.assertEqual(ax_map[axfree_thm], [], f"Expected [] axioms on {axfree_thm}")
        for choice_free_thm in (
            "all11_mem_or_omitted",
            "one_block_exponents_coprime",
            "one_block_cyclotomic_companion_quotient_forcing",
            "one_block_331_companion_forcing_and_mod8_obstruction",
            "bernoulli_nat_pow_step",
            "bernoulli_nat_ratio_lt",
            "ripple_carry_alternating_cascade_and_mersenne_triples",
            "berg_meinardus_nonseparable_ripple_carry_preimage_impossibility",
            "berg_meinardus_sliding_window_kgram_impossibility",
            "cousin_diamond5_q6_noninteger_avoids_cone6",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[choice_free_thm],
                f"Expected choice-free proof on {choice_free_thm}",
            )

        w8_src = (pkg_dir / "CollatzFormal/Wave8WholeSpace.lean").read_text(encoding="utf-8")
        for doc, thm_name in re.findall(r"/--\s*(.*?)\s*-/\s*theorem\s+([A-Za-z0-9_']+)\b", w8_src, flags=re.S):
            if "`[]` axioms" in doc:
                self.assertEqual(ax_map.get(thm_name), [], f"False []-axiom docstring on {thm_name}")
            if "choice-free" in doc:
                self.assertNotIn("Classical.choice", ax_map.get(thm_name, []), f"False choice-free docstring on {thm_name}")
        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave8WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
        self.assertNotIn("(`[]` Axioms)", w8_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave8_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 8 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond5=True, D=True", out)
        self.assertLess(
            out.index("[Wave 7 Whole-Space Proof Loop]"),
            out.index("[Wave 8 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 8 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w8 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 61,
            "witness_bank_falsified_count": 24,
            "witness_bank_ground_truth_verified": True,
            "front_a_srs_10_of_11_and_towers": {
                "omit_r2_10_of_11_single_2d_cert_verified": False,
                "omit_r7_10_of_11_2level_2d_tower_verified": True,
                "omit_r5_10_of_11_3level_2d_tower_verified": True,
                "arts_giesl_1d_semantic_dp_verified": True,
                "interior_pumping_and_omega_k_stall_verified": True,
            },
            "front_b_cyclotomic_331_and_laurent": {
                "exact_first_two_coprime_primes_verified": True,
                "companion_factorizations_and_m1_cancellation_verified": True,
                "twoblock_331_floor_99_159_verified": True,
                "laurent_taylor_column_extrapolation_verified": True,
            },
            "front_c_ripple_window_and_diamond5": {
                "ripple_carry_cascade_mersenne_and_bernoulli_verified": True,
                "sliding_window_kgram_family_verified": True,
                "cousin_diamond5_outside_cones456_descent_verified": False,
                "cousin_diamond5_cone6_return_and_spiral_verified": True,
                "cousin_diamond5_countermodels_verified": True,
            },
            "front_d_cross_scale_and_markov_mod6": {
                "cross_scale_q0_biconditional_verified": True,
                "multiscale_surviving_q0_nodup_verified": True,
                "markov_bijection_and_mod6_lock_verified": False,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave8_whole_space_campaign",
            return_value=failed_w8,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False", buf_fail.getvalue())
        self.assertIn("T_diamond5=False", buf_fail.getvalue())
        self.assertIn("D=False", buf_fail.getvalue())


class TestWave9WholeSpaceCampaign(unittest.TestCase):
    """Deep unit, edge-case, corruption, and Lean 4 kernel tests for Wave 9."""

    def test_wave9_exports_witness_bank_and_all_four_fronts(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w9_front_a_srs_d2_barrier_d3_omit_r9_and_zantema,
            audit_w9_front_b_laurent_4x4_twobase_and_coprime_sieve,
            audit_w9_front_c_stateful_automaton_barrier_and_diamond6,
            audit_w9_front_d_global_collision_and_markov_pow3,
            load_witness_bank,
            run_wave9_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )

        for exported_sym in (
            "run_lsb_automaton",
            "run_msb_automaton",
            "run_lsb_transducer",
            "run_msb_transducer",
            "loop_unroll_word",
            "is_diamond6_cone7",
            "cousin_diamond6_step_int",
            "cousin_diamond6_step_q6",
            "cousin_diamond6_block_return",
            "audit_w9_front_a_srs_d2_barrier_d3_omit_r9_and_zantema",
            "audit_w9_front_b_laurent_4x4_twobase_and_coprime_sieve",
            "audit_w9_front_c_stateful_automaton_barrier_and_diamond6",
            "audit_w9_front_d_global_collision_and_markov_pow3",
            "run_wave9_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 27)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 15)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 9)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 13)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 68)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 28)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 68)
        self.assertEqual(truth["failed_witness_ids"], ())

        w9 = run_wave9_whole_space_campaign()
        self.assertTrue(w9["passed"])
        self.assertEqual(w9["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w9["universality_gate_passed"])
        self.assertGreaterEqual(w9["witness_bank_total_entries"], 68)
        self.assertGreaterEqual(w9["witness_bank_falsified_count"], 28)

        fa = audit_w9_front_a_srs_d2_barrier_d3_omit_r9_and_zantema()
        self.assertTrue(fa["omit_r9_10_of_11_5level_3d_tower_verified"])
        self.assertTrue(fa["zantema_mod_m_semantic_algebra_verified"])
        self.assertTrue(fa["s9_mod2_labelled_7level_2d_tower_verified"])
        self.assertTrue(fa["s9_subseq_pumping_zero_diag_obstruction_verified"])
        self.assertTrue(fa["s9_parikh_syzygy_and_boundary_nontri_2d_collapse_verified"])

        fb = audit_w9_front_b_laurent_4x4_twobase_and_coprime_sieve()
        self.assertTrue(fb["laurent_4x4_three_closed_forms_and_cone_verified"])
        self.assertTrue(fb["twobase_4x4_resonant_zero_9_16_2_verified"])
        self.assertTrue(fb["coprime_primes_p3_45661129_and_p4_107889071_verified"])
        self.assertTrue(fb["joint_331_and_107889071_floors_verified"])
        self.assertTrue(fb["solo_p3_p4_companion_quotient_forcing_verified"])

        fc = audit_w9_front_c_stateful_automaton_barrier_and_diamond6()
        self.assertTrue(fc["stateful_automaton_q_factorial_family_verified"])
        self.assertTrue(fc["stateful_transducer_affine_and_mersenne_barrier_verified"])
        self.assertTrue(fc["cousin_diamond6_outside_cones4567_descent_verified"])
        self.assertTrue(fc["cousin_diamond6_cone7_return_and_spiral_verified"])
        self.assertTrue(fc["cousin_diamond6_countermodels_verified"])

        fd = audit_w9_front_d_global_collision_and_markov_pow3()
        self.assertGreater(fd["mixed_q0_qpos_collisions_found"], 0)
        self.assertTrue(fd["global_all_pairs_classification_verified"])
        self.assertTrue(fd["global_first_hit_injectivity_verified"])
        self.assertTrue(fd["markov_mod18_and_pow3_memory_annihilation_verified"])
        self.assertTrue(fd["markov_mod18_table_and_multistep_equidistribution_verified"])

    def test_wave9_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis import cs_forest_transfer as cft
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_mixed_q0_qpos_raw_disjointness,
            _dynamic_pred_phi2_on_cousin_diamond6_outside_cones456,
            _dynamic_pred_stateful_q2_automaton_distinguishes_multi_even,
            _dynamic_pred_third_coprime_prime_escapes_mod8_13,
            _dynamic_pred_twobase_4x4_laurent_det_nonzero_for_all_coprime,
            cousin_diamond5_step_q6,
            cousin_diamond6_block_return,
            cousin_diamond6_step_int,
            cousin_diamond6_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond6_cone7,
            load_witness_bank,
            loop_unroll_word,
            run_lsb_automaton,
            run_lsb_transducer,
            run_msb_automaton,
            run_msb_transducer,
            trivial_loop_extension,
            verify_witness_bank_ground_truth,
        )

        # Boundary checks for LSB/MSB automata & Mealy transducers (n = 0, 1, 2, 800, 1600, 3200, Mersenne)
        zero_parity_tbl = [(1, 0), (0, 1)]
        self.assertEqual(run_lsb_automaton(2, zero_parity_tbl, 0, 0), 0)
        self.assertEqual(run_msb_automaton(2, zero_parity_tbl, 0, 0), 0)
        self.assertEqual(run_lsb_automaton(2, zero_parity_tbl, 1, 0), 1)
        self.assertEqual(run_msb_automaton(2, zero_parity_tbl, 1, 0), 1)
        self.assertEqual(run_lsb_transducer(2, zero_parity_tbl, [(1, 2), (3, 4)], 0, 0), 0)
        self.assertEqual(run_msb_transducer(2, zero_parity_tbl, [(1, 2), (3, 4)], 0, 0), 0)
        # Parity-of-popcount Q = 2 Mealy transducer emits 0 on all 0-transitions (constant on 800 vs 3200),
        # yet grows linearly along Mersenne 1-spines 2^k - 1!
        pop_parity_tbl = [(0, 1), (1, 0)]
        pop_emit_tbl = [(0, 1), (0, 0)]
        self.assertEqual(
            run_msb_transducer(2, pop_parity_tbl, pop_emit_tbl, 0, 800),
            run_msb_transducer(2, pop_parity_tbl, pop_emit_tbl, 0, 3200),
        )
        self.assertEqual(run_msb_transducer(2, pop_parity_tbl, pop_emit_tbl, 0, (1 << 10) - 1), 5)
        # Q = 2 zero-parity separates 800 vs 1600 yet collides on 800 vs 3200!
        self.assertNotEqual(
            run_lsb_automaton(2, zero_parity_tbl, 0, 800),
            run_lsb_automaton(2, zero_parity_tbl, 0, 1600),
        )
        self.assertEqual(
            run_lsb_automaton(2, zero_parity_tbl, 0, 800),
            run_lsb_automaton(2, zero_parity_tbl, 0, 3200),
        )
        self.assertEqual(
            run_msb_automaton(2, zero_parity_tbl, 0, 800),
            run_msb_automaton(2, zero_parity_tbl, 0, 3200),
        )

        # Boundary checks for loop_unroll_word (q = 0 vs q >= 1)
        self.assertEqual(loop_unroll_word((1,), 0, 0), trivial_loop_extension((1,), 0))
        self.assertEqual(loop_unroll_word((1, 1), 0, 2), trivial_loop_extension((1, 1), 2))
        self.assertEqual(loop_unroll_word((1,), 1, 0), (1, 0, 0, 0, 1))
        self.assertEqual(loop_unroll_word((1,), 1, 1), (1, 0, 0, 0, 1, 0, 1))
        self.assertEqual(
            cft.exact_backward_quotient(1, loop_unroll_word((1,), 1, 1), 0),
            cft.exact_backward_quotient(1, (1,), 1),
        )
        self.assertEqual(cft.exact_backward_quotient(1, (1,), 1), 5)

        # Threshold & boundary checks for T_diamond6 and Cone 7
        self.assertFalse(is_diamond6_cone7(31_957))        # < 294101
        self.assertFalse(is_diamond6_cone7(294_100))       # < 294101
        self.assertTrue(is_diamond6_cone7(294_101))        # 32768 * 9 - 811 (minimal Cone 7 member)
        self.assertFalse(is_diamond6_cone7(32_768 * 9 * 5 - 811))  # coprime23(x + 811) == 5 != 1
        self.assertTrue(is_diamond6_cone7(21_232_853))     # 2^18 * 81 - 811
        self.assertEqual(cousin_diamond6_step_int(294_101), 6_893)
        self.assertEqual(cousin_diamond6_step_int(6_893), 2_585)
        self.assertEqual(cousin_diamond6_step_int(21_232_853), 497_645)
        self.assertEqual(cousin_diamond6_step_int(497_645), 186_617)
        self.assertEqual(cousin_diamond6_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond6_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond6_block_return(294_101), (13, 1))
        self.assertEqual(cousin_diamond6_block_return(21_232_853), (19, 1))
        self.assertEqual(cousin_diamond6_block_return(2_285), (11, 1))
        self.assertEqual(cousin_diamond6_block_return(3), (1, 5))

        # Verify non-integer Q_(6)^+ rationals (including 294101/7) ALWAYS avoid Cone 7
        cur_294101_7 = Fraction(294_101, 7)
        for _ in range(19):
            cur_294101_7 = cousin_diamond6_step_q6(cur_294101_7)
        self.assertEqual(cur_294101_7, Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 2_285, 294_101, 294_101 * den - 811 * den + 1):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond6_step_q6(f_q6),
                        cousin_diamond5_step_q6(f_q6),
                    )

        # Error-path validation across all Wave 9 primitives
        for fn in (run_lsb_automaton, run_msb_automaton):
            for bad_q in (0, -1, True, False, 1.5, "2"):
                with self.assertRaises(ValueError):
                    fn(bad_q, [(0, 0)], 0, 5)  # type: ignore[arg-type]
            for bad_tbl in ([], [(0,)], [(0, 2)], [(0, True)], "00"):
                with self.assertRaises(ValueError):
                    fn(1, bad_tbl, 0, 5)  # type: ignore[arg-type]
            for bad_init in (-1, 1, True, False, "0"):
                with self.assertRaises(ValueError):
                    fn(1, [(0, 0)], bad_init, 5)  # type: ignore[arg-type]
            for bad_n in (-1, True, False, 2.5, "800"):
                with self.assertRaises(ValueError):
                    fn(1, [(0, 0)], 0, bad_n)  # type: ignore[arg-type]

        for tfn in (run_lsb_transducer, run_msb_transducer):
            for bad_emit in ([], [(1,)], [(-1, 0)], [(0, True)], "00"):
                with self.assertRaises(ValueError):
                    tfn(1, [(0, 0)], bad_emit, 0, 5)  # type: ignore[arg-type]

        for bad_u in ((), (0, 1), (1, 0), (1, 2, 1), (True,), "1"):
            with self.assertRaises(ValueError):
                loop_unroll_word(bad_u, 1, 0)  # type: ignore[arg-type]
        for bad_qm in (-1, True, False, 1.5, "1"):
            with self.assertRaises(ValueError):
                loop_unroll_word((1,), bad_qm, 0)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                loop_unroll_word((1,), 1, bad_qm)  # type: ignore[arg-type]

        for bad_x in (True, False, 2.5, "294101"):
            with self.assertRaises(ValueError):
                is_diamond6_cone7(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond6_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond6_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_q in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond6_step_int(7, q=bad_q)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond6_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond6_step_q6(bad_frac)

        # Synthetic witness-bank check on all 5 Wave 9 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_STATEFUL_Q2_12320_VS_49280",
                    "seed": 8213,
                    "next_compressed": 12320,  # m_{2,1} = 3 * 4^6 + 32
                    "multi_even_preimage": 49280,  # 4 * 12320
                    "kills_mechanisms": ["stateful_q2"],
                },
                {
                    "witness_id": "SYNTH_D6_CONE7_1358953685",
                    "seed": 1358953685,  # 2^24 * 81 - 811 -> 31850477 (Phi_2 jumps upward)
                    "kills_mechanisms": ["phi2_on_diamond6"],
                },
                {
                    "witness_id": "SYNTH_MIXED_RAY_21",
                    "seed": 21,
                    "core_word": [1],
                    "q_index": 2,
                    "mixed_q0_unroll_word": list(loop_unroll_word((1,), 2, 1)),
                    "kills_mechanisms": ["mixed_q0_qpos"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_TWOBASE_RESONANT_W27_K64_U4",
                    "W": 27,
                    "K": 64,
                    "gap_sign": 1,
                    "laurent_twobase_4x4_u": 4,  # 27^2 * 16 * 80^2 == 64^2 * 81 * 15^2
                    "kills_mechanisms": ["twobase_4x4"],
                },
                {
                    "witness_id": "SYNTH_THIRD_COPRIME_MOD8_1",
                    "W": 11,
                    "K": 41,
                    "gap_sign": 1,
                    "third_coprime_order_prime": 45_661_129,
                    "kills_mechanisms": ["third_coprime_mod8"],
                },
            ]
            synth_p = Path(tmpdir) / "synth_w9.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthStatefulQ2", _dynamic_pred_stateful_q2_automaton_distinguishes_multi_even,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_STATEFUL_Q2_12320_VS_49280"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthD6", _dynamic_pred_phi2_on_cousin_diamond6_outside_cones456,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_D6_CONE7_1358953685"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthTwoBase4x4", _dynamic_pred_twobase_4x4_laurent_det_nonzero_for_all_coprime,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("log2_3_convergents", "SYNTH_TWOBASE_RESONANT_W27_K64_U4"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthThirdPrime", _dynamic_pred_third_coprime_prime_escapes_mod8_13,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("log2_3_convergents", "SYNTH_THIRD_COPRIME_MOD8_1"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthMixedRay", _dynamic_pred_mixed_q0_qpos_raw_disjointness,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("z_pos_high_glide", "SYNTH_MIXED_RAY_21"))

            # Verify primary ground-truth corruption detection across all 7 new Wave 9 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_STATEFUL_Q2_COLLISION_800_VS_3200", "multi_even_preimage", 1600),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND6_CONE7_21232853_JUMP", "cousin_diamond6_steps_to_1", 18),
                ("z_pos_high_glide", "ZPOS_RAY_MIXED_Q0_Q1_COLLISION_5", "mixed_q0_unroll_word", [1, 0, 0, 1, 0, 1]),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND6_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND6_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_TWOBASE_4X4_RESONANT_ZERO_W9_K16_U2", "laurent_twobase_4x4_det", 1),
                ("log2_3_convergents", "COPRIME_PRIMES_45661129_MOD8_1_AND_107889071_MOD8_7", "fourth_ord2_mod_p", 10567),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w9_all7.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 9 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_STATEFUL_Q2_COLLISION_800_VS_3200", "multi_even_step_exp", 3),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND6_CONE7_21232853_JUMP", "phi_diamond2_next", 42264334361375),
                ("log2_3_convergents", "LAURENT_TWOBASE_4X4_RESONANT_ZERO_W9_K16_U2", "laurent_twobase_4x4_u", 1),
                ("log2_3_convergents", "COPRIME_PRIMES_45661129_MOD8_1_AND_107889071_MOD8_7", "third_ord32_mod_p", 922),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w9_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

    def test_wave9_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 58)
        self.assertGreaterEqual(res["theorems_audited"], 1985)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 592)
        self.assertTrue(any(Path(p).name == "Wave9WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w9_theorems = (
            "omit_r9_10_of_11_admits_3d_hw_tower",
            "infinite_all11_srs_chain_requires_infinitely_many_r2_r5_r7_r9",
            "collatz_mod_m_is_exact_semantic_model",
            "zantema_semantic_labelling_soundness",
            "s9_mod2_labelled_admits_2d_hw_tower",
            "no_infinite_s9_srs_chain",
            "s9_subseq_pumping_and_d2_zero_diag_obstruction",
            "s9_d2_interior_lower_tri_level_collapse",
            "s9_d2_boundary_nontri_and_parikh_syzygy_obstruction",
            "laurent_4x4_confluent_and_twobase_nonvanishing",
            "nat_func_pigeonhole",
            "gauss_euclid_lemma",
            "lucas_order_implies_isPrimeNat",
            "coprime_primes_45661129_and_107889071_cert",
            "w9_joint_lcm_arith_cert",
            "one_block_331_forces_mod8_escape_and_joint_p4_floors",
            "p3_p4_companion_arith_cert",
            "p3_and_p4_cyclotomic_companion_quotient_forcing",
            "fin_unary_iter_factorial_period",
            "berg_meinardus_stateful_automaton_preimage_impossibility",
            "fin_unary_iter_and_sum_period_sub1",
            "berg_meinardus_stateful_transducer_preimage_impossibility",
            "cousinDiamond6StepInt_ofNat_eq",
            "cousin_diamond6_outside_cones4567_strict_descent",
            "not_cone7_six_mul_pow9_sub1",
            "cousin_diamond6_cones4567_exact_return",
            "cousin_diamond6_global_convergence",
            "cousin_diamond6_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond6_q6_noninteger_avoids_cone7",
            "cousin_diamond6_counter_model_separation",
            "one_generator_q_pos_all_weights_first_hit",
            "global_one_generator_collision_classification",
            "canonicalSuffixShift_mod18_and_pow3_memory_annihilation",
            "nat_fin_inj_implies_surj",
            "markovShift_mod18_bijection_and_multistep_fiber_equidistribution",
        )
        for thm in w9_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        for axfree_thm in (
            "omit_r9_10_of_11_admits_3d_hw_tower",
            "s9_mod2_labelled_admits_2d_hw_tower",
            "w9_joint_lcm_arith_cert",
            "p3_p4_companion_arith_cert",
            "cousin_diamond6_counter_model_separation",
        ):
            self.assertEqual(ax_map[axfree_thm], [], f"Expected [] axioms on {axfree_thm}")

        for choice_free_thm in (
            "collatz_mod_m_is_exact_semantic_model",
            "nat_func_pigeonhole",
            "gauss_euclid_lemma",
            "lucas_order_implies_isPrimeNat",
            "coprime_primes_45661129_and_107889071_cert",
            "p3_and_p4_cyclotomic_companion_quotient_forcing",
            "fin_unary_iter_factorial_period",
            "berg_meinardus_stateful_automaton_preimage_impossibility",
            "fin_unary_iter_and_sum_period_sub1",
            "berg_meinardus_stateful_transducer_preimage_impossibility",
            "cousin_diamond6_q6_noninteger_avoids_cone7",
            "nat_fin_inj_implies_surj",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[choice_free_thm],
                f"Expected choice-free proof on {choice_free_thm}",
            )

        w9_src = (pkg_dir / "CollatzFormal/Wave9WholeSpace.lean").read_text(encoding="utf-8")
        for doc, thm_name in re.findall(r"/--\s*(.*?)\s*-/\s*theorem\s+([A-Za-z0-9_']+)\b", w9_src, flags=re.S):
            if "`[]` axioms" in doc:
                self.assertEqual(ax_map.get(thm_name), [], f"False []-axiom docstring on {thm_name}")
            if "choice-free" in doc:
                self.assertNotIn("Classical.choice", ax_map.get(thm_name, []), f"False choice-free docstring on {thm_name}")
        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave9WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
        self.assertNotIn("(`[]` Axioms)", w9_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave9_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 9 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond6=True, D=True", out)
        self.assertLess(
            out.index("[Wave 8 Whole-Space Proof Loop]"),
            out.index("[Wave 9 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 9 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w9 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 68,
            "witness_bank_falsified_count": 28,
            "witness_bank_ground_truth_verified": True,
            "front_a_srs_d3_and_zantema": {
                "omit_r9_10_of_11_5level_3d_tower_verified": False,
                "zantema_mod_m_semantic_algebra_verified": True,
                "s9_mod2_labelled_7level_2d_tower_verified": True,
                "s9_subseq_pumping_zero_diag_obstruction_verified": True,
                "s9_parikh_syzygy_and_boundary_nontri_2d_collapse_verified": True,
            },
            "front_b_laurent_4x4_and_coprime_sieve": {
                "laurent_4x4_three_closed_forms_and_cone_verified": True,
                "twobase_4x4_resonant_zero_9_16_2_verified": True,
                "coprime_primes_p3_45661129_and_p4_107889071_verified": True,
                "joint_331_and_107889071_floors_verified": True,
                "solo_p3_p4_companion_quotient_forcing_verified": True,
            },
            "front_c_stateful_automaton_and_diamond6": {
                "stateful_automaton_q_factorial_family_verified": True,
                "stateful_transducer_affine_and_mersenne_barrier_verified": True,
                "cousin_diamond6_outside_cones4567_descent_verified": False,
                "cousin_diamond6_cone7_return_and_spiral_verified": True,
                "cousin_diamond6_countermodels_verified": True,
            },
            "front_d_global_collision_and_markov_pow3": {
                "global_all_pairs_classification_verified": True,
                "global_first_hit_injectivity_verified": True,
                "markov_mod18_and_pow3_memory_annihilation_verified": False,
                "markov_mod18_table_and_multistep_equidistribution_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave9_whole_space_campaign",
            return_value=failed_w9,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False", buf_fail.getvalue())
        self.assertIn("T_diamond6=False", buf_fail.getvalue())
        self.assertIn("D=False", buf_fail.getvalue())


class TestWave10WholeSpaceCampaign(unittest.TestCase):
    """Wave 10 whole-space campaign, edge-case, corruption, CLI, and Lean 4 kernel tests."""

    def test_wave10_whole_space_campaign_and_package_exports(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w10_front_a_srs_omit_r8_termination_and_labelled_syzygies,
            audit_w10_front_b_coprime_prime_divisor_law_mod24_and_laurent_6x6,
            audit_w10_front_c_stern_ocn_barrier_and_diamond7,
            audit_w10_front_d_dyadic_window_pinning_and_markov_mod54,
            load_witness_bank,
            run_wave10_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )
        from collatz_analysis.formal_proofs import generate_full_proof_suite_report

        for exported_sym in (
            "stern_diatomic",
            "run_msb_one_counter_ocn",
            "is_diamond7_cone8",
            "cousin_diamond7_step_int",
            "cousin_diamond7_step_q6",
            "cousin_diamond7_block_return",
            "laurent_twobase_6x6_det_matrix",
            "laurent_twobase_6x6_det_closed",
            "audit_w10_front_a_srs_omit_r8_termination_and_labelled_syzygies",
            "audit_w10_front_b_coprime_prime_divisor_law_mod24_and_laurent_6x6",
            "audit_w10_front_c_stern_ocn_barrier_and_diamond7",
            "audit_w10_front_d_dyadic_window_pinning_and_markov_mod54",
            "run_wave10_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 30)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 16)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 10)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 15)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 75)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 32)
        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W10_H1_STERN_BROCOT_2REGULAR_AND_ONE_COUNTER_OCN_PREIMAGE_WEIGHTS",
            "W10_H2_LABELLED_PARIKH_TOWERS_ON_SWAPS_AND_OMEGA4_DIAMOND7_BARRIER",
            "W10_H3_TWOBASE_6X6_ODD_U_NONVANISHING_AND_MOD24_11_13_COPRIME_PRIMES",
            "W10_H4_WEIGHT_BLIND_DYADIC_WINDOW_SHIFT_PINNING",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 75)
        self.assertEqual(truth["failed_witness_ids"], ())

        w10 = run_wave10_whole_space_campaign()
        self.assertTrue(w10["passed"])
        self.assertEqual(w10["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w10["universality_gate_passed"])
        self.assertGreaterEqual(w10["witness_bank_total_entries"], 75)
        self.assertGreaterEqual(w10["witness_bank_falsified_count"], 32)

        fa = audit_w10_front_a_srs_omit_r8_termination_and_labelled_syzygies()
        self.assertTrue(fa["fixed_point_swap_preservation_verified"])
        self.assertTrue(fa["m3_s9_2level_1d_and_all11_goe_removal_verified"])
        self.assertTrue(fa["twosided_l2_r2_omit_r8_14_and_omit_r3_4_removal_verified"])
        self.assertTrue(fa["twosided_l2_r6_omit_r8_2level_termination_verified"])
        self.assertTrue(fa["labelled_parikh_syzygy_barriers_verified"])

        fb = audit_w10_front_b_coprime_prime_divisor_law_mod24_and_laurent_6x6()
        self.assertTrue(fb["coprime_order_lagrange_and_mod24_reciprocity_verified"])
        self.assertTrue(fb["two_block_shared_mersenne_mod24_and_r2_squeeze_verified"])
        self.assertTrue(fb["laurent_6x6_single_base_t5u1_verified"])
        self.assertTrue(fb["laurent_6x6_single_base_t2u3_and_confluent_extrapolation_verified"])
        self.assertTrue(fb["laurent_6x6_twobase_closed_form_and_cone_verified"])
        self.assertTrue(fb["laurent_6x6_exact_zero_locus_and_u1_u2_flips_verified"])

        fc = audit_w10_front_c_stern_ocn_barrier_and_diamond7()
        self.assertTrue(fc["stern_brocot_2regular_spines_verified"])
        self.assertTrue(fc["stern_alternating_01_fib_and_zero_excess_ocn_verified"])
        self.assertTrue(fc["one_counter_ocn_pumping_dichotomy_verified"])
        self.assertTrue(fc["cousin_diamond7_outside_cones45678_descent_verified"])
        self.assertTrue(fc["cousin_diamond7_cone8_5tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond7_countermodels_verified"])

        fd = audit_w10_front_d_dyadic_window_pinning_and_markov_mod54()
        self.assertTrue(fd["markov_mod54_bijection_and_27_lock_verified"])
        self.assertTrue(fd["dyadic_window_envelope_and_unique_shift_pinning_verified"])
        self.assertTrue(fd["dyadic_window_occupancy_and_diagonal_l2_energy_verified"])

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave10_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave10_whole_space_campaign"]["passed"])

    def test_wave10_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        from itertools import product
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_mod24_11_13_prime_admits_coprime_orders,
            _dynamic_pred_phi2_on_cousin_diamond7_outside_cones4567,
            _dynamic_pred_stern_or_q1_ocn_separates_preimages,
            _dynamic_pred_twobase_6x6_odd_u_nonzero_and_u2_cone_pos,
            _dynamic_pred_weight_blind_dyadic_window_shift_pinning,
            cousin_diamond2_phi,
            cousin_diamond6_step_q6,
            cousin_diamond7_block_return,
            cousin_diamond7_step_int,
            cousin_diamond7_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond6_cone7,
            is_diamond7_cone8,
            laurent_twobase_6x6_det_closed,
            laurent_twobase_6x6_det_matrix,
            load_witness_bank,
            run_msb_one_counter_ocn,
            stern_diatomic,
            verify_witness_bank_ground_truth,
        )

        # Boundary checks for 2-regular Stern-Brocot diatomic sequence
        for n_val, exp_stern in (
            (0, 0), (1, 1), (2, 1), (3, 2), (4, 1), (5, 3), (6, 2),
            (37, 11), (56, 3), (112, 3), (224, 3),
        ):
            self.assertEqual(stern_diatomic(n_val), exp_stern)

        # Boundary & non-regularity checks for 1-counter pushdown OCN
        # Dyck OCN: push on 1 (dz[1]=1, dp[1]=1), pop on 0 when c>0 (dz[0]=0, dp[0]=-1)
        self.assertEqual(run_msb_one_counter_ocn(1, [(0, 1)], [(-1, 1)], 0, 1), (0, 1))
        self.assertEqual(run_msb_one_counter_ocn(1, [(0, 1)], [(-1, 1)], 0, 1, c0=3), (0, 4))
        self.assertEqual(run_msb_one_counter_ocn(1, [((0, 0), (0, 1))], [((0, -1), (0, 1))], 0, 56), (0, 0))
        self.assertEqual(run_msb_one_counter_ocn(1, [(0, 1)], [(-1, 1)], 0, 112), (0, 0))
        # Reverse-Dyck OCN (inc on 1 when c==0, dec on 0 when c>0, inc on 0 when c==0): separates 56 vs 112!
        self.assertNotEqual(
            run_msb_one_counter_ocn(1, [(1, 1)], [(-1, 1)], 0, 56)[1] == 0,
            run_msb_one_counter_ocn(1, [(1, 1)], [(-1, 1)], 0, 112)[1] == 0,
        )
        # Yet ALL 36 Q = 1 OCNs lock (c == 0) identically on 56 vs 224 = 4 * 56!
        for dz0, dz1 in product((0, 1), repeat=2):
            for dp0, dp1 in product((-1, 0, 1), repeat=2):
                c56 = run_msb_one_counter_ocn(1, [(dz0, dz1)], [(dp0, dp1)], 0, 56)[1]
                c224 = run_msb_one_counter_ocn(1, [(dz0, dz1)], [(dp0, dp1)], 0, 224)[1]
                self.assertEqual(c56 == 0, c224 == 0)

        # Boundary, resonant-zero, sign-flip, & convergent-cone checks for 6x6 two-base Laurent determinants
        for w_e, k_e, u_e in ((0, 0, 1), (0, 5, 2), (5, 0, 2), (9, 16, 1), (27, 64, 2)):
            self.assertEqual(
                laurent_twobase_6x6_det_matrix(w_e, k_e, u_e),
                laurent_twobase_6x6_det_closed(w_e, k_e, u_e),
            )
        self.assertEqual(laurent_twobase_6x6_det_matrix(9, 16, 1), 0)
        self.assertEqual(laurent_twobase_6x6_det_matrix(27, 64, 2), 0)
        self.assertEqual(laurent_twobase_6x6_det_closed(243, 832, 3), 0)
        self.assertGreater(laurent_twobase_6x6_det_matrix(2, 3, 1), 0)
        self.assertLess(laurent_twobase_6x6_det_matrix(5, 8, 1), 0)
        self.assertLess(laurent_twobase_6x6_det_matrix(3, 5, 2), 0)
        self.assertGreater(laurent_twobase_6x6_det_matrix(5, 8, 2), 0)
        for w_c, k_c in ((1, 1), (3, 5), (5, 8), (12, 19)):
            self.assertGreater(laurent_twobase_6x6_det_matrix(w_c, k_c, 3), 0)

        # Boundary & 5-tier cascade checks for T_diamond7 and Cone 8
        self.assertFalse(is_diamond7_cone8(4_159_701))             # < 12548309
        self.assertFalse(is_diamond7_cone8(12_548_308))            # < 12548309
        self.assertTrue(is_diamond7_cone8(12_548_309))             # 2^22 * 3 - 34603 (minimal Cone 8)
        self.assertFalse(is_diamond7_cone8((1 << 22) * 15 - 34_603))  # coprime23 == 5 != 1
        self.assertEqual(cousin_diamond7_step_int(12_548_309), 294_101)
        self.assertEqual(cousin_diamond7_step_int(294_101), 6_893)
        self.assertEqual(cousin_diamond7_step_int(6_893), 2_585)
        self.assertEqual(cousin_diamond7_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond7_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond7_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond7_block_return(12_548_309), (14, 1))
        x_jump8 = 3 * (1 << 113) - 34_603
        y_jump8 = cousin_diamond7_step_int(x_jump8)
        self.assertTrue(is_diamond7_cone8(x_jump8))
        self.assertTrue(is_diamond6_cone7(y_jump8))
        self.assertGreater(cousin_diamond2_phi(y_jump8), cousin_diamond2_phi(x_jump8))
        self.assertEqual(cousin_diamond7_block_return(x_jump8), (104, 1))

        # Non-integer Q_(6)^+ rationals (including 12548309/7) ALWAYS bypass Cone 8
        for den in (5, 7, 11, 13):
            for num in (1, 19, 294_101, 12_548_309, 12_548_309 * den - 34_603 * den + 1):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond7_step_q6(f_q6),
                        cousin_diamond6_step_q6(f_q6),
                    )

        # Error-path validation across all Wave 10 primitives
        for bad_n in (-1, True, False, 1.5, "56"):
            with self.assertRaises(ValueError):
                stern_diatomic(bad_n)  # type: ignore[arg-type]

        for bad_q in (0, -1, True, False, 1.5, "1"):
            with self.assertRaises(ValueError):
                run_msb_one_counter_ocn(bad_q, [(0, 0)], [(0, 0)], 0, 5)  # type: ignore[arg-type]
        for bad_q0 in (-1, 1, True, False, "0"):
            with self.assertRaises(ValueError):
                run_msb_one_counter_ocn(1, [(0, 0)], [(0, 0)], bad_q0, 5)  # type: ignore[arg-type]
        for bad_n_ocn in (0, -2, True, False, 2.5, "56"):
            with self.assertRaises(ValueError):
                run_msb_one_counter_ocn(1, [(0, 0)], [(0, 0)], 0, bad_n_ocn)  # type: ignore[arg-type]
        for bad_c0 in (-1, True, False, 1.5, "0"):
            with self.assertRaises(ValueError):
                run_msb_one_counter_ocn(1, [(0, 0)], [(0, 0)], 0, 5, c0=bad_c0)  # type: ignore[arg-type]
        for bad_dz in ([], [(0,)], [(-1, 0)], [(0, 2)], [(0, True)], [((1, 0), (0, 0))]):
            with self.assertRaises(ValueError):
                run_msb_one_counter_ocn(1, bad_dz, [(0, 0)], 0, 5)  # type: ignore[arg-type]
        for bad_dp in ([], [(0,)], [(-2, 0)], [(0, 2)], [(0, True)], [((1, 0), (0, 0))]):
            with self.assertRaises(ValueError):
                run_msb_one_counter_ocn(1, [(0, 0)], bad_dp, 0, 5)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_msb_one_counter_ocn(2, [(0, 0), (0, 0)], [(0, 0), (0, 0)], 0, 5)  # Q=2 needs (q, dc) tuples

        for det_fn in (laurent_twobase_6x6_det_matrix, laurent_twobase_6x6_det_closed):
            for bad_args in ((-1, 2, 1), (2, -1, 1), (2, 3, 0), (True, 3, 1), (2, 3, False), (2.5, 3, 1)):
                with self.assertRaises(ValueError):
                    det_fn(*bad_args)  # type: ignore[arg-type]

        for bad_x in (True, False, 2.5, "12548309"):
            with self.assertRaises(ValueError):
                is_diamond7_cone8(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond7_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond7_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond7_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond7_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond7_step_q6(bad_frac)

        # Synthetic witness-bank check on all 5 Wave 10 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_STERN_OCN_800_VS_3200",
                    "seed": 533,
                    "next_compressed": 800,  # 800 % 3 == 2; all 36 Q=1 OCNs lock (c==0) on 800 vs 3200!
                    "ocn_q1_multi_even_preimage": 3200,
                    "kills_mechanisms": ["stern_ocn"],
                },
                {
                    "witness_id": "SYNTH_D7_CONE8_K275_M1",
                    "seed": 3 * (1 << 275) - 34_603,  # 275 = 113 + 162: 3^5 | (2^274 - 5767) jumps Phi_2 upward
                    "kills_mechanisms": ["phi2_on_diamond7"],
                },
                {
                    "witness_id": "SYNTH_DYADIC_M10_L8_SPLIT_1205_VS_1613",
                    "seed": 1205,
                    "core_word": [1, 0, 0, 0, 0, 1, 0, 1],
                    "dyadic_window_exp_m": 10,
                    "dyadic_partner_core_word": [1, 0, 0, 1, 0, 0, 1, 1],
                    "kills_mechanisms": ["weight_blind_dyadic"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_TWOBASE_6X6_W243_K832_U3",
                    "W": 243,
                    "K": 832,
                    "gap_sign": 1,
                    "laurent_twobase_6x6_u": 3,  # odd u = 3: 8 * 728 * 243 == 27 * 63 * 832
                    "kills_mechanisms": ["twobase_6x6_odd_u"],
                },
                {
                    "witness_id": "SYNTH_MOD24_11_PRIME_59",
                    "W": 5,
                    "K": 8,
                    "gap_sign": 1,
                    "mod24_excluded_prime": 59,  # 59 % 24 == 11
                    "kills_mechanisms": ["mod24_coprime"],
                },
            ]
            synth_p = Path(tmpdir) / "synth_w10.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthSternOCN", _dynamic_pred_stern_or_q1_ocn_separates_preimages,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_STERN_OCN_800_VS_3200"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthD7", _dynamic_pred_phi2_on_cousin_diamond7_outside_cones4567,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_D7_CONE8_K275_M1"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthTwoBase6x6", _dynamic_pred_twobase_6x6_odd_u_nonzero_and_u2_cone_pos,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("log2_3_convergents", "SYNTH_TWOBASE_6X6_W243_K832_U3"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthMod24", _dynamic_pred_mod24_11_13_prime_admits_coprime_orders,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("log2_3_convergents", "SYNTH_MOD24_11_PRIME_59"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthDyadicPin", _dynamic_pred_weight_blind_dyadic_window_shift_pinning,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("z_pos_high_glide", "SYNTH_DYADIC_M10_L8_SPLIT_1205_VS_1613"))

            # Verify primary ground-truth corruption detection across all 7 new Wave 10 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_STERN_AND_OCN_PREIMAGE_COLLAPSE_56_VS_224", "stern_seed", 10),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND7_CONE8_JUMP", "cousin_diamond7_steps_to_1", 103),
                ("z_pos_high_glide", "ZPOS_DYADIC_WINDOW_M8_L6_WEIGHT_SPLIT_301_VS_403", "dyadic_partner_seed", 405),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND7_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND7_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_TWOBASE_6X6_ODD_U1_ZERO_9_16_AND_U2_CONE_FLIP", "laurent_twobase_6x6_det", 1),
                ("log2_3_convergents", "COPRIME_PRIME_MOD24_11_13_RECIPROCITY_EXCLUSION_D13", "mod24_ord32", 6),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w10_all7.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 10 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_STERN_AND_OCN_PREIMAGE_COLLAPSE_56_VS_224", "ocn_q1_multi_even_preimage", 112),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND7_CONE8_JUMP", "cousin_diamond7_next", 294101),
                ("z_pos_high_glide", "ZPOS_DYADIC_WINDOW_M8_L6_WEIGHT_SPLIT_301_VS_403", "dyadic_window_exp_m", 9),
                ("log2_3_convergents", "LAURENT_TWOBASE_6X6_ODD_U1_ZERO_9_16_AND_U2_CONE_FLIP", "cone_flip_u2_neg_pair", [5, 8]),
                ("log2_3_convergents", "COPRIME_PRIME_MOD24_11_13_RECIPROCITY_EXCLUSION_D13", "mod24_companion_ord2", 5),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w10_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

    def test_wave10_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 59)
        self.assertGreaterEqual(res["theorems_audited"], 2129)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 599)
        self.assertTrue(any(Path(p).name == "Wave10WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w10_theorems = (
            "zantema_fixed_point_swap_commutators",
            "collatz_l2_is_exact_left_semantic_model",
            "two_sided_zantema_semantic_labelling_soundness",
            "s9_mod3_2level_termination_and_all11_goe_removal_cert",
            "omit_r8_twosided_mod6_admits_2d_hw_tower",
            "omit_r8_10_of_11_unlabelled_terminates",
            "positive_parikh_syzygy_blocks_all_omega_towers",
            "labelled_swap_parikh_syzygy_barriers",
            "labelled_swap_parikh_syzygy_barriers_complete",
            "natProdRange_inj_eq_fact",
            "fermat_little_mod_prime",
            "exists_exact_mult_order_mod_prime",
            "coprime_dvd_of_dvd_mul_aux",
            "one_block_all_prime_divisors_coprime_order_and_totient",
            "gauss_lemma_mod_prime",
            "mod24_11_13_quadratic_reciprocity_and_one_block_exclusion",
            "squeeze46_up_to_40_cert",
            "two_block_shared_mersenne_mod24_and_even_order_obstructions",
            "laurent_6x6_exact_factorization_and_zero_locus",
            "laurent_6x6_single_base_t5u1_and_confluent_extrapolation",
            "stern_brocot_2regular_preimage_impossibility",
            "stern_alternating_01_cascade_fib",
            "ocn_unary_zero_run_semilinear_dichotomy",
            "one_counter_ocn_preimage_impossibility",
            "zero_excess_ocn_and_zero_inc_preimage_impossibility",
            "cousinDiamond7StepInt_ofNat_eq",
            "cousin_diamond7_outside_cones45678_strict_descent",
            "not_cone8_six_mul_pow9_sub1",
            "cousin_diamond7_cones45678_exact_return",
            "cousin_diamond7_global_convergence",
            "cousin_diamond7_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond7_q6_noninteger_avoids_cone8",
            "cousin_diamond7_counter_model_separation",
            "markovShift_mod54_bijection_and_four_ones_27_lock",
            "affineCarry_add_pow2_le_pow3_mul_pow2",
            "dyadic_window_unique_shift_pinning_and_l2_energy",
        )
        for thm in w10_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        for axfree_thm in (
            "collatzSemL2_lt",
            "evalCollatzSemL2_lt",
            "not_cone8_of_mod3_ne_2",
            "cousin_diamond7_counter_model_separation",
            "mem_filter_w10",
            "noDupNat_filter",
            "squeeze46_up_to_40_cert",
        ):
            self.assertEqual(ax_map[axfree_thm], [], f"Expected [] axioms on {axfree_thm}")

        for choice_free_thm in (
            "collatz_l2_is_exact_left_semantic_model",
            "s9_mod3_2level_termination_and_all11_goe_removal_cert",
            "omit_r8_twosided_mod6_admits_2d_hw_tower",
            "natProdRange_inj_eq_fact",
            "fermat_little_mod_prime",
            "exists_exact_mult_order_mod_prime",
            "coprime_dvd_of_dvd_mul_aux",
            "one_block_all_prime_divisors_coprime_order_and_totient",
            "laurent_6x6_exact_factorization_and_zero_locus",
            "stern_brocot_2regular_preimage_impossibility",
            "stern_alternating_01_cascade_fib",
            "ocn_unary_zero_run_semilinear_dichotomy",
            "cousin_diamond7_q6_noninteger_avoids_cone8",
            "affineCarry_add_pow2_le_pow3_mul_pow2",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[choice_free_thm],
                f"Expected choice-free proof on {choice_free_thm}",
            )

        w10_src = (pkg_dir / "CollatzFormal/Wave10WholeSpace.lean").read_text(encoding="utf-8")
        for doc, thm_name in re.findall(r"/--\s*(.*?)\s*-/\s*theorem\s+([A-Za-z0-9_']+)\b", w10_src, flags=re.S):
            if "`[]` axioms" in doc:
                self.assertEqual(ax_map.get(thm_name), [], f"False []-axiom docstring on {thm_name}")
            if "choice-free" in doc:
                self.assertNotIn("Classical.choice", ax_map.get(thm_name, []), f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave10WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
        self.assertNotIn("(`[]` Axioms)", w10_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave10_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 10 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond7=True, D=True", out)
        self.assertLess(
            out.index("[Wave 9 Whole-Space Proof Loop]"),
            out.index("[Wave 10 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 10 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w10 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 75,
            "witness_bank_falsified_count": 32,
            "witness_bank_ground_truth_verified": True,
            "front_a_srs_omit_r8_and_syzygies": {
                "fixed_point_swap_preservation_verified": True,
                "m3_s9_2level_1d_and_all11_goe_removal_verified": True,
                "twosided_l2_r2_omit_r8_14_and_omit_r3_4_removal_verified": True,
                "twosided_l2_r6_omit_r8_2level_termination_verified": False,
                "labelled_parikh_syzygy_barriers_verified": True,
            },
            "front_b_coprime_law_mod24_and_laurent_6x6": {
                "coprime_order_lagrange_and_mod24_reciprocity_verified": True,
                "two_block_shared_mersenne_mod24_and_r2_squeeze_verified": False,
                "laurent_6x6_single_base_t5u1_verified": True,
                "laurent_6x6_single_base_t2u3_and_confluent_extrapolation_verified": True,
                "laurent_6x6_twobase_closed_form_and_cone_verified": True,
                "laurent_6x6_exact_zero_locus_and_u1_u2_flips_verified": True,
            },
            "front_c_stern_ocn_and_diamond7": {
                "stern_brocot_2regular_spines_verified": True,
                "stern_alternating_01_fib_and_zero_excess_ocn_verified": False,
                "one_counter_ocn_pumping_dichotomy_verified": True,
                "cousin_diamond7_outside_cones45678_descent_verified": False,
                "cousin_diamond7_cone8_5tier_cascade_verified": True,
                "cousin_diamond7_countermodels_verified": True,
            },
            "front_d_dyadic_window_and_markov_mod54": {
                "markov_mod54_bijection_and_27_lock_verified": False,
                "dyadic_window_envelope_and_unique_shift_pinning_verified": True,
                "dyadic_window_occupancy_and_diagonal_l2_energy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave10_whole_space_campaign",
            return_value=failed_w10,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("T_diamond7=False, D=False", buf_fail.getvalue())


class TestWave11WholeSpaceCampaign(unittest.TestCase):
    """End-to-end verification of Wave 11 whole-space red-team, Lean 4 kernel, & CLI gates."""

    def test_wave11_whole_space_campaign_and_witness_bank(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w11_front_a_left_anchored_dp_and_mersenne_r8_barrier,
            audit_w11_front_b_reciprocity_sylow_and_laurent_t3u2,
            audit_w11_front_c_general_mixed_sign_ocn_and_diamond8,
            audit_w11_front_d_supercritical_dyadic_and_markov_mod162,
            load_witness_bank,
            run_wave11_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )
        from collatz_analysis.formal_proofs import generate_full_proof_suite_report

        for exported_sym in (
            "run_lsb_one_counter_ocn",
            "run_msb_pda_stack",
            "mod9_backward_collatz_branch_next",
            "is_diamond8_cone9",
            "cousin_diamond8_step_int",
            "cousin_diamond8_step_q6",
            "cousin_diamond8_block_return",
            "laurent_twobase_6x6_t3u2_det_matrix",
            "laurent_twobase_6x6_t3u2_det_closed",
            "laurent_twobase_8x8_t4u2_det_matrix",
            "audit_w11_front_a_left_anchored_dp_and_mersenne_r8_barrier",
            "audit_w11_front_b_reciprocity_sylow_and_laurent_t3u2",
            "audit_w11_front_c_general_mixed_sign_ocn_and_diamond8",
            "audit_w11_front_d_supercritical_dyadic_and_markov_mod162",
            "run_wave11_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 35)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 17)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 11)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 18)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 85)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 36)
        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W11_H1_GENERAL_MIXED_SIGN_OCN_MODE_AND_SLOPE_PREIMAGE_WEIGHTS",
            "W11_H2_FINITE_LEFT_RIGHT_CARRIER_MERSENNE_R8_AND_OMEGA5_DIAMOND8_BARRIER",
            "W11_H3_TWOBASE_6X6_T3U2_EVEN_U_NONVANISHING_AND_MOD24_5_17_EVEN_GCD",
            "W11_H4_LENGTH_BLIND_DYADIC_SHIFT_PINNING_AND_SUBCRITICAL_LENGTH_CEILING",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 85)
        self.assertEqual(truth["failed_witness_ids"], ())

        w11 = run_wave11_whole_space_campaign()
        self.assertTrue(w11["passed"])
        self.assertEqual(w11["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w11["universality_gate_passed"])
        self.assertGreaterEqual(w11["witness_bank_total_entries"], 85)
        self.assertGreaterEqual(w11["witness_bank_falsified_count"], 36)

        fa = audit_w11_front_a_left_anchored_dp_and_mersenne_r8_barrier()
        self.assertTrue(fa["left_anchored_dp_and_omit_r2_termination_verified"])
        self.assertTrue(fa["twosided_m3_m6_omit_r3_and_all11_cascades_verified"])
        self.assertTrue(fa["universal_mersenne_b1_t2_lock_and_r8_cycle_verified"])
        self.assertTrue(fa["higher_carriers_k2_4_8_m6_12_18_and_flip2_verified"])

        fb = audit_w11_front_b_reciprocity_sylow_and_laurent_t3u2()
        self.assertTrue(fb["reciprocity_mod24_complete_and_sylow_verified"])
        self.assertTrue(fb["twoblock_cubic_quintic_octic_floors_verified"])
        self.assertTrue(fb["companion_quotient_cascades_and_mblock_sylow_verified"])
        self.assertTrue(fb["confluent_t2_t3_extrapolation_8x8_and_laplace_verified"])
        self.assertTrue(fb["laurent_8x8_twobase_t4u2_divisibility_and_cone_flip_verified"])
        self.assertTrue(fb["laurent_6x6_t3u2_closed_form_odd_u_and_cone_pos_verified"])

        fc = audit_w11_front_c_general_mixed_sign_ocn_and_diamond8()
        self.assertTrue(fc["general_mixed_sign_ocn_mode_and_dual_pumping_verified"])
        self.assertTrue(fc["lsb_raw_counter_ocn_and_pda_two_counter_verified"])
        self.assertTrue(fc["all_ocn_raw_counter_and_mod9_branch_descent_verified"])
        self.assertTrue(fc["cousin_diamond8_outside_cones4to9_descent_verified"])
        self.assertTrue(fc["cousin_diamond8_cone9_6tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond8_countermodels_verified"])

        fd = audit_w11_front_d_supercritical_dyadic_and_markov_mod162()
        self.assertTrue(fd["first_hit_shift_ge3_and_pow3_ones_verified"])
        self.assertTrue(fd["markov_mod162_bijection_and_81_lock_verified"])
        self.assertTrue(fd["dyadic_supercritical_shift_multiplicity_verified"])
        self.assertTrue(fd["surviving_window_leaves_mod162_and_fiber_equidist_verified"])

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave11_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave11_whole_space_campaign"]["passed"])

    def test_wave11_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _canonical_pda_q2_g3_table,
            _dynamic_pred_asym_slope_q2_ocn_mersenne_bypass_weight,
            _dynamic_pred_length_blind_dyadic_shift_pinning_or_subcritical,
            _dynamic_pred_mixed_sign_q2_ocn_mode_separates_preimages,
            _dynamic_pred_mod24_5_17_prime_forces_even_gcd,
            _dynamic_pred_pda_q2_g3_stack_separates_preimages,
            _dynamic_pred_phi2_on_cousin_diamond8_outside_cones4to8,
            _dynamic_pred_twobase_6x6_t3u2_even_u_nonzero_and_all_pos,
            _dynamic_pred_twobase_8x8_t4u2_cone_positivity,
            cousin_diamond2_phi,
            cousin_diamond7_step_q6,
            cousin_diamond8_block_return,
            cousin_diamond8_step_int,
            cousin_diamond8_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond7_cone8,
            is_diamond8_cone9,
            laurent_twobase_6x6_t3u2_det_closed,
            laurent_twobase_6x6_t3u2_det_matrix,
            laurent_twobase_8x8_t4u2_det_matrix,
            load_witness_bank,
            mod9_backward_collatz_branch_next,
            run_lsb_one_counter_ocn,
            run_msb_one_counter_ocn,
            run_msb_pda_stack,
            verify_witness_bank_ground_truth,
        )

        # Mixed-sign Q = 2 OCN boundary checks (separates 56 vs 224, yet collapses 12416 vs 49664)
        dz_mix = [((1, 0), (0, 1)), ((0, 0), (1, 1))]
        dp_mix = [((1, 0), (0, 1)), ((0, -1), (1, -1))]
        self.assertEqual(run_msb_one_counter_ocn(2, dz_mix, dp_mix, 0, 56)[1], 2)
        self.assertEqual(run_msb_one_counter_ocn(2, dz_mix, dp_mix, 0, 224)[1], 1)
        self.assertEqual(run_msb_one_counter_ocn(2, dz_mix, dp_mix, 0, 12_416), (1, 0))
        self.assertEqual(run_msb_one_counter_ocn(2, dz_mix, dp_mix, 0, 49_664), (1, 0))
        self.assertEqual(run_lsb_one_counter_ocn(1, [(0, 1)], [(-1, 1)], 0, 1), (0, 1))
        self.assertEqual(run_lsb_one_counter_ocn(1, [(0, 1)], [(-1, 1)], 0, 1, c0=2), (0, 3))
        self.assertEqual(
            run_lsb_one_counter_ocn(2, dz_mix, dp_mix, 0, 12_416)[0],
            run_lsb_one_counter_ocn(2, dz_mix, dp_mix, 0, 49_664)[0],
        )

        # Boundary, odd-u non-vanishing, all-u cone positivity, & even-u resonant-zero checks on T3U2 6x6
        for w_e, k_e, u_e in ((0, 0, 1), (0, 5, 2), (5, 0, 2), (1, 1, 1), (1, 2, 1), (3, 8, 2), (9, 16, 1)):
            self.assertEqual(
                laurent_twobase_6x6_t3u2_det_matrix(w_e, k_e, u_e),
                laurent_twobase_6x6_t3u2_det_closed(w_e, k_e, u_e),
            )
        self.assertEqual(laurent_twobase_6x6_t3u2_det_matrix(3, 8, 2), 0)
        self.assertEqual(laurent_twobase_6x6_t3u2_det_matrix(1, 2, 1), -96)
        self.assertEqual(laurent_twobase_6x6_t3u2_det_matrix(2, 3, 1), -675)  # 3^2 > 2^3 (sharpness of 3^W < 2^K)
        self.assertEqual(laurent_twobase_6x6_t3u2_det_matrix(12, 19, 1), -165_699)  # 3^12 > 2^19 (sharpness of 3^W < 2^K)
        self.assertNotEqual(laurent_twobase_6x6_t3u2_det_matrix(9, 16, 1), 0)
        for u_c in (1, 2, 3, 4):
            for w_c, k_c in ((3, 5), (5, 8), (17, 27), (41, 65), (306, 485)):
                self.assertGreater(laurent_twobase_6x6_t3u2_det_closed(w_c, k_c, u_c), 0)

        # Boundary & cone sign-flip checks on 8x8 two-base T4U2 & multi-symbol context-free PDA stack
        self.assertEqual(laurent_twobase_8x8_t4u2_det_matrix(0, 0, 1), 0)
        self.assertEqual(laurent_twobase_8x8_t4u2_det_matrix(3, 5, 1), -559_794_375)
        self.assertEqual(laurent_twobase_8x8_t4u2_det_matrix(3, 5, 4), -20_487_059_690_701_585_693_359_375)
        self.assertGreater(laurent_twobase_8x8_t4u2_det_matrix(5, 8, 4), 0)

        pda_tbl = _canonical_pda_q2_g3_table()
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 1), (1, 1, 1))
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 56), (0, 1, 1))
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 224), (1, 0, 0))
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 12_416), (0, 1, 1))
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 49_664), (1, 0, 0))
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 8), (0, 1, 1))
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 32), (1, 0, 0))
        self.assertEqual(run_msb_pda_stack(2, 3, pda_tbl, 0, 512), (0, 1, 1))

        # Boundary & 6-tier cascade checks for T_diamond8 and Cone 9
        self.assertFalse(is_diamond8_cone9(33_462_157))
        self.assertFalse(is_diamond8_cone9(100_571_020))
        self.assertTrue(is_diamond8_cone9(100_571_021))  # 2^25 * 3 - 92275 (minimal Cone 9)
        self.assertFalse(is_diamond8_cone9((1 << 25) * 15 - 92_275))  # coprime23 == 5 != 1
        y_c8 = cousin_diamond8_step_int(100_571_021)
        self.assertEqual(y_c8, 37_714_133)
        self.assertTrue(is_diamond7_cone8(y_c8))
        self.assertGreater(cousin_diamond2_phi(y_c8), cousin_diamond2_phi(100_571_021))
        self.assertEqual(cousin_diamond8_step_int(37_714_133), 883_925)
        self.assertEqual(cousin_diamond8_step_int(883_925), 20_717)
        self.assertEqual(cousin_diamond8_step_int(20_717), 7_769)
        self.assertEqual(cousin_diamond8_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond8_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond8_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond8_block_return(100_571_021), (16, 1))
        self.assertEqual(cousin_diamond8_step_int(-1), -1)
        self.assertEqual(cousin_diamond8_step_int(-5), -7)

        # Non-integer Q_(6)^+ rationals (including 100571021/7) ALWAYS bypass Cone 9
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond8_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 12_548_309, 100_571_021, 100_571_021 * den - 92_275 * den + 1):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond8_step_q6(f_q6),
                        cousin_diamond7_step_q6(f_q6),
                    )

        # Error-path validation across all Wave 11 primitives
        for bad_q in (0, -1, True, False, 1.5, "1"):
            with self.assertRaises(ValueError):
                run_lsb_one_counter_ocn(bad_q, [(0, 0)], [(0, 0)], 0, 5)  # type: ignore[arg-type]
        for bad_q0 in (-1, 1, True, False, "0"):
            with self.assertRaises(ValueError):
                run_lsb_one_counter_ocn(1, [(0, 0)], [(0, 0)], bad_q0, 5)  # type: ignore[arg-type]
        for bad_n_ocn in (0, -2, True, False, 2.5, "56"):
            with self.assertRaises(ValueError):
                run_lsb_one_counter_ocn(1, [(0, 0)], [(0, 0)], 0, bad_n_ocn)  # type: ignore[arg-type]
        for bad_c0 in (-1, True, False, 1.5, "0"):
            with self.assertRaises(ValueError):
                run_lsb_one_counter_ocn(1, [(0, 0)], [(0, 0)], 0, 5, c0=bad_c0)  # type: ignore[arg-type]
        for bad_dz in ([], [(0,)], [(-1, 0)], [(0, 2)], [(0, True)], [((1, 0), (0, 0))]):
            with self.assertRaises(ValueError):
                run_lsb_one_counter_ocn(1, bad_dz, [(0, 0)], 0, 5)  # type: ignore[arg-type]
        for bad_dp in ([], [(0,)], [(-2, 0)], [(0, 2)], [(0, True)], [((1, 0), (0, 0))]):
            with self.assertRaises(ValueError):
                run_lsb_one_counter_ocn(1, [(0, 0)], bad_dp, 0, 5)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_lsb_one_counter_ocn(2, [(0, 0), (0, 0)], [(0, 0), (0, 0)], 0, 5)

        for det_fn in (
            laurent_twobase_6x6_t3u2_det_matrix,
            laurent_twobase_6x6_t3u2_det_closed,
            laurent_twobase_8x8_t4u2_det_matrix,
        ):
            for bad_args in ((-1, 2, 1), (2, -1, 1), (2, 3, 0), (True, 3, 1), (2, 3, False), (2.5, 3, 1)):
                with self.assertRaises(ValueError):
                    det_fn(*bad_args)  # type: ignore[arg-type]

        for bad_pda_args in (
            (0, 3, pda_tbl, 0, 8),
            (2, 0, pda_tbl, 0, 8),
            (True, 3, pda_tbl, 0, 8),
            (2, 3, pda_tbl, -1, 8),
            (2, 3, pda_tbl, 2, 8),
            (2, 3, pda_tbl, 0, 0),
            (2, 3, pda_tbl, 0, True),
            (2, 3, [], 0, 8),
            (2, 3, {}, 0, 8),
        ):
            with self.assertRaises(ValueError):
                run_msb_pda_stack(*bad_pda_args)  # type: ignore[arg-type]
        for bad_op in (("unknown",), ("pop", 1), ("replace", 3), ("push", 0, 3)):
            bad_tbl = dict(pda_tbl)
            bad_tbl[(0, 0, 1)] = (0, bad_op)
            with self.assertRaises(ValueError):
                run_msb_pda_stack(2, 3, bad_tbl, 0, 8)

        for bad_x in (True, False, 2.5, "100571021"):
            with self.assertRaises(ValueError):
                is_diamond8_cone9(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond8_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond8_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond8_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond8_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond8_step_q6(bad_frac)

        # Constructive Mod-9 backward Collatz branch-descent happy/boundary/error checks
        for x_res9 in (5, 7, 8, 10, 11, 13):  # covers all 6 invertible mod-9 classes {5,7,8,1,2,4}
            nxt_b = mod9_backward_collatz_branch_next(lambda n_v: (1, n_v.bit_length()), x_res9)
            self.assertGreater(nxt_b, x_res9)
            self.assertGreaterEqual(nxt_b, 5)
            self.assertNotEqual(nxt_b % 3, 0)
            self.assertLessEqual(nxt_b, 128 * x_res9)
        for m0_cut in (3, 10, 25):
            cur_ev = 6 * m0_cut + 5
            for _ in range(5):
                nxt_ev = mod9_backward_collatz_branch_next(lambda n_v: (1, 1), cur_ev)
                self.assertGreater(nxt_ev, cur_ev)
                self.assertGreaterEqual(nxt_ev, 2 * m0_cut)
                self.assertNotEqual(nxt_ev % 3, 0)
                cur_ev = nxt_ev
        with self.assertRaises(ValueError):
            mod9_backward_collatz_branch_next("not_callable", 5)  # type: ignore[arg-type]
        for bad_bx in (0, 4, 6, 9, -5, True, False, 5.5, "5"):
            with self.assertRaises(ValueError):
                mod9_backward_collatz_branch_next(lambda n_v: (1, 1), bad_bx)  # type: ignore[arg-type]
        for bad_wt in ((0, 1), (1, 0), (-1, 2), (True, 1), (1,), "1/2"):
            with self.assertRaises(ValueError):
                mod9_backward_collatz_branch_next(lambda _n: bad_wt, 5)  # type: ignore[return-value]

        # Synthetic witness-bank check on all 5 Wave 11 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_MIXED_Q2_OCN_794624_VS_3178496",
                    "seed": 529_749,
                    "next_compressed": 794_624,  # 97 * 2^13 (% 3 == 2): both MSB & LSB mixed Q=2 modes collide!
                    "ocn_q2_multi_even_preimage": 3_178_496,
                    "kills_mechanisms": ["mixed_q2_ocn"],
                },
                {
                    "witness_id": "SYNTH_D8_CONE9_K27_M1",
                    "seed": 3 * (1 << 27) - 92_275,  # 402560909: Cone 9 jumps Phi_2 upward into Cone 8!
                    "kills_mechanisms": ["phi2_on_diamond8"],
                },
                {
                    "witness_id": "SYNTH_DYADIC_LEN_M7_W3_SPLIT_141_VS_151",
                    "seed": 141,
                    "core_word": [1, 0, 0, 1, 0, 0, 0, 0, 1],
                    "dyadic_length_window_m": 7,
                    "dyadic_length_partner_word": [1, 1, 1],
                    "kills_mechanisms": ["length_blind_dyadic"],
                },
                {
                    "witness_id": "SYNTH_PDA_Q2_G3_20_VS_1280",
                    "seed": 13,
                    "next_compressed": 20,  # 20 % 3 == 2: PDA (Q=2, G=3) locks 20 vs 64 * 20 = 1280!
                    "pda_q2_g3_multi_even_preimage": 1_280,
                    "kills_mechanisms": ["pda_q2_g3"],
                },
                {
                    "witness_id": "SYNTH_ASYM_SLOPE_Q2_OCN_M8",
                    "seed": 5,
                    "next_compressed": 8,  # 8 % 3 == 2: w(16) + w(5) = 31/75 > 1/8 = w(8)!
                    "asym_ocn_even_preimage": 16,
                    "kills_mechanisms": ["asym_slope_q2_ocn"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_T3U2_EVEN_U2_ZERO_3_8_SYN",
                    "W": 3,
                    "K": 8,
                    "gap_sign": 1,
                    "laurent_twobase_6x6_t3u2_u": 2,
                    "kills_mechanisms": ["t3u2_even_u"],
                },
                {
                    "witness_id": "SYNTH_MOD24_5_17_ESCAPE_101_AND_233",
                    "W": 2,
                    "K": 4,
                    "gap_sign": 1,
                    "mod24_5_escape_prime": 101,
                    "mod24_17_escape_prime": 233,
                    "kills_mechanisms": ["mod24_5_17_escape"],
                },
                {
                    "witness_id": "SYNTH_T4U2_8X8_CONE_NEG_3_5",
                    "W": 3,
                    "K": 5,
                    "gap_sign": 1,
                    "laurent_twobase_8x8_t4u2_u1_det": -559_794_375,
                    "kills_mechanisms": ["t4u2_8x8_cone_pos"],
                },
            ]
            synth_p = Path(tmpdir) / "synth_w11.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthMixedOCN", _dynamic_pred_mixed_sign_q2_ocn_mode_separates_preimages,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_MIXED_Q2_OCN_794624_VS_3178496"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthD8", _dynamic_pred_phi2_on_cousin_diamond8_outside_cones4to8,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_D8_CONE9_K27_M1"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthT3U2", _dynamic_pred_twobase_6x6_t3u2_even_u_nonzero_and_all_pos,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("log2_3_convergents", "SYNTH_T3U2_EVEN_U2_ZERO_3_8_SYN"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthMod24Escape", _dynamic_pred_mod24_5_17_prime_forces_even_gcd,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("log2_3_convergents", "SYNTH_MOD24_5_17_ESCAPE_101_AND_233"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthDyadicLenPin", _dynamic_pred_length_blind_dyadic_shift_pinning_or_subcritical,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("z_pos_high_glide", "SYNTH_DYADIC_LEN_M7_W3_SPLIT_141_VS_151"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthPDAQ2G3", _dynamic_pred_pda_q2_g3_stack_separates_preimages,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("z_pos_high_glide", "SYNTH_PDA_Q2_G3_20_VS_1280"))
            g7 = evaluate_hypothesis_against_witness_bank(
                "SynthT4U2Cone", _dynamic_pred_twobase_8x8_t4u2_cone_positivity,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g7["minimal_failure"], ("log2_3_convergents", "SYNTH_T4U2_8X8_CONE_NEG_3_5"))
            g8 = evaluate_hypothesis_against_witness_bank(
                "SynthAsymSlopeOCN", _dynamic_pred_asym_slope_q2_ocn_mersenne_bypass_weight,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g8["minimal_failure"], ("z_pos_high_glide", "SYNTH_ASYM_SLOPE_Q2_OCN_M8"))

            # Verify primary ground-truth corruption detection across all 10 new Wave 11 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_MIXED_SIGN_Q2_OCN_PREIMAGE_COLLAPSE", "ocn_q2_56_counter", 1),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND8_CONE9_100571021_JUMP", "cousin_diamond8_steps_to_1", 15),
                ("z_pos_high_glide", "ZPOS_DYADIC_WINDOW_M6_W3_LENGTH_SPLIT_69_VS_75", "dyadic_length_partner_seed", 77),
                ("z_pos_high_glide", "ZPOS_PDA_STACK_Q2_G3_COLLISION_8_VS_512", "pda_q2_g3_multi_even_preimage", 256),
                ("z_pos_high_glide", "ZPOS_ASYMMETRIC_SLOPE_Q2_OCN_MERSENNE_BYPASS", "asym_ocn_target_sum", "5/16"),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND8_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND8_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_TWOBASE_6X6_T3U2_EVEN_U2_ZERO_3_8_AND_OUTER_FLIP", "laurent_twobase_6x6_t3u2_det", 1),
                ("log2_3_convergents", "RECIPROCITY_MOD24_5_17_ODD_GCD_ESCAPE_29_AND_89", "mod24_5_escape_ord32", 14),
                ("log2_3_convergents", "LAURENT_TWOBASE_8X8_T4U2_CONE_FLIP_3_5_VS_5_8", "laurent_twobase_8x8_t4u2_u1_det", 1),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w11_all10.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 11 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_MIXED_SIGN_Q2_OCN_PREIMAGE_COLLAPSE", "ocn_q2_multi_even_preimage", 24_832),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND8_CONE9_100571021_JUMP", "cousin_diamond8_next", 37_714_131),
                ("z_pos_high_glide", "ZPOS_DYADIC_WINDOW_M6_W3_LENGTH_SPLIT_69_VS_75", "dyadic_supercritical_excess", 10),
                ("z_pos_high_glide", "ZPOS_PDA_STACK_Q2_G3_COLLISION_8_VS_512", "pda_q2_g3_12416_height", 0),
                ("z_pos_high_glide", "ZPOS_ASYMMETRIC_SLOPE_Q2_OCN_MERSENNE_BYPASS", "asym_ocn_mersenne_k4_sum", "200/1225"),
                ("log2_3_convergents", "LAURENT_TWOBASE_6X6_T3U2_EVEN_U2_ZERO_3_8_AND_OUTER_FLIP", "t3u2_outer_neg_pair", [5, 8]),
                ("log2_3_convergents", "RECIPROCITY_MOD24_5_17_ODD_GCD_ESCAPE_29_AND_89", "cubic_excluded_ord2", 18),
                ("log2_3_convergents", "LAURENT_TWOBASE_8X8_T4U2_CONE_FLIP_3_5_VS_5_8", "t4u2_cone_pos_u4_pair", [3, 5]),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w11_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

    def test_wave11_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 61)
        self.assertGreaterEqual(res["theorems_audited"], 2253)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 611)
        self.assertTrue(any(Path(p).name == "Wave11WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave11WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w11_theorems = (
            "artsGieslSemanticDP1D_interior_invariant_and_dp1_strict",
            "left_anchored_dp2_chain_reduction",
            "positive_parikh_syzygy_fast_blocks_all_omega_towers",
            "twosided_mod3_and_mod6_omit_r3_and_all11_certs",
            "r8CycleParikh_telescopes",
            "universal_left_model_mersenne_b1_t2_lock",
            "deltaL_flip2_period2_no_fixed_point_cert",
            "higher_left_carriers_k4_k8_and_mersenne_r8_lock",
            "sylow_prime_dvd_order_of_pow_ne_one",
            "full_two_sylow_dvd_order_of_half_minus_one",
            "complete_mod24_and_sylow_reciprocity_obstructions",
            "m_block_shared_mersenne_sylow_and_one_block_companion_cascades",
            "intDet_natAbs_le_fact_mul_colProd",
            "partialStretchMat_step_det",
            "laurent_single_base_all_T_exact_det",
            "laurent_universal_single_base_upgraded_confluent_and_laplace_bound",
            "twoBaseT3U2_poly_identity",
            "t3u2_odd_u_bracket_nonzero",
            "laurent_6x6_t3u2_factorization_and_cone_positivity",
            "laurent_8x8_twobase_t4u2_congruence_divisibility_and_cone_flip",
            "iterOCN1_eq_iterOCN0_flip",
            "asymSlopeQ2_mersenne_bypass_and_zpos_refutation_cert",
            "runMSBOneCounterOCN_counter_le_bitLength",
            "runLSBOneCounterOCN_counter_le_bitLength",
            "mod9ShiftTo8_spec",
            "poly_bitlength_denominator_preimage_impossibility",
            "unconditional_all_ocn_raw_counter_and_poly_bitlength_preimage_impossibility",
            "general_mixed_sign_ocn_preimage_impossibility",
            "canonical_pda_q2_g3_separates_and_collides_cert",
            "lsb_mixed_sign_ocn_raw_counter_impossibility_and_bounded_pda_pumping",
            "eventual_poly_bitlength_denominator_preimage_impossibility",
            "unconditional_general_pda_stack_height_and_arbitrary_init_ocn_impossibility",
            "cousinDiamond8StepInt_ofNat_eq",
            "cousin_diamond8_outside_cones4to9_strict_descent",
            "not_cone9_six_mul_pow9_sub1",
            "cousin_diamond8_cones4to9_exact_return",
            "cousin_diamond8_global_convergence",
            "cousin_diamond8_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond8_q6_noninteger_avoids_cone9",
            "cousin_diamond8_counter_model_separation",
            "first_hit_q0_iff_shift_ge_three_and_pow3_ones",
            "markovShift_mod162_bijection_and_five_ones_81_lock",
            "dyadic_window_supercritical_shift_multiplicity",
            "dyadic_window_surviving_leaves_mod162_fiber_and_cell_occupancy",
        )
        for thm in w11_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        for axfree_thm in (
            "interior9_head_ne_L_and_nonempty",
            "srsReaches_omitR2_trans",
            "artsGieslSemanticDP1D_interior_invariant_and_dp1_strict",
            "getPairAtW11_replicate",
            "deltaL_flip2_period2_no_fixed_point_cert",
            "iterOCN1_eq_iterOCN0_flip",
            "asymSlopeQ2_mersenne_bypass_and_zpos_refutation_cert",
            "canonical_pda_q2_g3_separates_and_collides_cert",
            "not_cone9_of_mod3_ne_2",
            "cousin_diamond8_counter_model_separation",
        ):
            self.assertEqual(ax_map[axfree_thm], [], f"Expected [] axioms on {axfree_thm}")

        for choice_free_thm in (
            "universal_left_model_mersenne_b1_t2_lock",
            "higher_left_carriers_k4_k8_and_mersenne_r8_lock",
            "sylow_prime_dvd_order_of_pow_ne_one",
            "full_two_sylow_dvd_order_of_half_minus_one",
            "intDet_natAbs_le_fact_mul_colProd",
            "twoBaseT3U2_poly_identity",
            "poly_bitlength_denominator_preimage_impossibility",
            "unconditional_all_ocn_raw_counter_and_poly_bitlength_preimage_impossibility",
            "general_mixed_sign_ocn_preimage_impossibility",
            "lsb_mixed_sign_ocn_raw_counter_impossibility_and_bounded_pda_pumping",
            "eventual_poly_bitlength_denominator_preimage_impossibility",
            "unconditional_general_pda_stack_height_and_arbitrary_init_ocn_impossibility",
            "not_cone9_six_mul_pow9_sub1",
            "cousin_diamond8_q6_noninteger_avoids_cone9",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[choice_free_thm],
                f"Expected choice-free proof on {choice_free_thm}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 11 Lean modules
        for w11_mod in ("Wave11WholeSpaceCore.lean", "Wave11WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w11_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w11_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w11_mod}: {import_lines}",
            )

        w11_src = (
            (pkg_dir / "CollatzFormal/Wave11WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave11WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertNotIn("-> True :=", w11_src)
        self.assertNotIn("fun _ _ _ => trivial", w11_src)
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w11_src)
        self.assertEqual(len(doc_matches), 34)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                if m_hdr is not None:
                    self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave11WholeSpaceCore.lean",
            "CollatzFormal/Wave11WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w11_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave11_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 11 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond8=True, D=True", out)
        self.assertLess(
            out.index("[Wave 10 Whole-Space Proof Loop]"),
            out.index("[Wave 11 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 11 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w11 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 85,
            "witness_bank_falsified_count": 36,
            "witness_bank_ground_truth_verified": True,
            "front_a_dp_twosided_and_mersenne_r8": {
                "left_anchored_dp_and_omit_r2_termination_verified": True,
                "twosided_m3_m6_omit_r3_and_all11_cascades_verified": False,
                "universal_mersenne_b1_t2_lock_and_r8_cycle_verified": True,
                "higher_carriers_k2_4_8_m6_12_18_and_flip2_verified": True,
            },
            "front_b_reciprocity_sylow_and_laurent_t3u2": {
                "reciprocity_mod24_complete_and_sylow_verified": True,
                "twoblock_cubic_quintic_octic_floors_verified": False,
                "companion_quotient_cascades_and_mblock_sylow_verified": True,
                "confluent_t2_t3_extrapolation_8x8_and_laplace_verified": True,
                "laurent_8x8_twobase_t4u2_divisibility_and_cone_flip_verified": True,
                "laurent_6x6_t3u2_closed_form_odd_u_and_cone_pos_verified": True,
            },
            "front_c_general_mixed_sign_ocn_and_diamond8": {
                "general_mixed_sign_ocn_mode_and_dual_pumping_verified": False,
                "lsb_raw_counter_ocn_and_pda_two_counter_verified": True,
                "all_ocn_raw_counter_and_mod9_branch_descent_verified": True,
                "cousin_diamond8_outside_cones4to9_descent_verified": True,
                "cousin_diamond8_cone9_6tier_cascade_verified": False,
                "cousin_diamond8_countermodels_verified": True,
            },
            "front_d_supercritical_dyadic_and_markov_mod162": {
                "first_hit_shift_ge3_and_pow3_ones_verified": True,
                "markov_mod162_bijection_and_81_lock_verified": False,
                "dyadic_supercritical_shift_multiplicity_verified": True,
                "surviving_window_leaves_mod162_and_fiber_equidist_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave11_whole_space_campaign",
            return_value=failed_w11,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("T_diamond8=False, D=False", buf_fail.getvalue())


class TestWave12WholeSpaceCampaign(unittest.TestCase):
    """End-to-end verification of Wave 12 whole-space red-team, Lean 4 kernel, & CLI gates."""

    def test_wave12_whole_space_campaign_and_witness_bank(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w12_front_a_nonparikh_omit_r3_and_dp2_m1_prefix,
            audit_w12_front_b_confluent_t_sq_9x9_and_mod24_1_sylow,
            audit_w12_front_c_exp_bitlength_and_diamond9,
            audit_w12_front_d_markov_mod486_and_cell_occupancy,
            load_witness_bank,
            run_wave12_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )
        from collatz_analysis.formal_proofs import generate_full_proof_suite_report

        self.assertEqual(ca.__all__, sorted(ca.__all__))
        for exported_sym in (
            "is_diamond9_cone10",
            "cousin_diamond9_step_int",
            "cousin_diamond9_step_q6",
            "cousin_diamond9_block_return",
            "laurent_twobase_9x9_t3u3_det_matrix",
            "laurent_twobase_9x9_t3u3_det_u1_closed",
            "audit_w12_front_a_nonparikh_omit_r3_and_dp2_m1_prefix",
            "audit_w12_front_b_confluent_t_sq_9x9_and_mod24_1_sylow",
            "audit_w12_front_c_exp_bitlength_and_diamond9",
            "audit_w12_front_d_markov_mod486_and_cell_occupancy",
            "run_wave12_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")
            self.assertIn(exported_sym, ca.__all__)

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 40)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 18)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 12)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 21)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 95)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 40)
        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W12_H1_SUBCRITICAL_EXP_BITLENGTH_AND_POLY_NUM_ANY_BASE_PREIMAGE_WEIGHTS",
            "W12_H2_OMIT_R3_NONPARIKH_TOWERS_AND_BOUNDED_PREFIX_DP2_RANKING",
            "W12_H3_MOD24_1_LOW_SYLOW_SUFFICIENCY_AND_9X9_OUTER_POSITIVITY",
            "W12_H4_SUBCRITICAL_CELL_SINGLE_LEAF_UNIQUENESS",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 95)
        self.assertEqual(truth["failed_witness_ids"], ())

        w12 = run_wave12_whole_space_campaign()
        self.assertTrue(w12["passed"])
        self.assertEqual(w12["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w12["universality_gate_passed"])
        self.assertGreaterEqual(w12["witness_bank_total_entries"], 95)
        self.assertGreaterEqual(w12["witness_bank_falsified_count"], 40)

        fa = audit_w12_front_a_nonparikh_omit_r3_and_dp2_m1_prefix()
        self.assertTrue(fa["commutator_diag_lock_and_2d_sharpness_verified"])
        self.assertTrue(fa["c39_c78_affine1d_diag_and_unitriangular_collapse_verified"])
        self.assertTrue(fa["c39_c78_zero_diag_non_unitriangular_collapse_verified"])
        self.assertTrue(fa["dp2_r_free_termination_and_m1_19_over_5_prefix_verified"])
        self.assertTrue(fa["dp2_m1_29_over_5_r3_firing_contrast_verified"])

        fb = audit_w12_front_b_confluent_t_sq_9x9_and_mod24_1_sylow()
        self.assertTrue(fb["confluent_general_order_t_and_4x4_multiu_verified"])
        self.assertTrue(fb["confluent_rank3_order_t_u3_and_u7_nondiv_verified"])
        self.assertTrue(fb["laurent_9x9_t3u3_closed_form_f61_and_cone_pos_verified"])
        self.assertTrue(fb["mod24_1_exact_sylow_biconditional_and_mblock_cascades_verified"])

        fc = audit_w12_front_c_exp_bitlength_and_diamond9()
        self.assertTrue(fc["exp_bitlength_critical_base_and_reverse_syracuse_verified"])
        self.assertTrue(fc["cousin_diamond9_outside_cones4to10_descent_verified"])
        self.assertTrue(fc["cousin_diamond9_cone10_7tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond9_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond9_countermodels_verified"])

        fd = audit_w12_front_d_markov_mod486_and_cell_occupancy()
        self.assertTrue(fd["markov_mod486_bijection_and_243_lock_verified"])
        self.assertTrue(fd["markov_mod486_surviving_leaves_and_fiber_equidist_verified"])
        self.assertTrue(fd["equal_shift_carry_spread_and_summed_occupancy_verified"])

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave12_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave12_whole_space_campaign"]["passed"])

    def test_wave12_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_dp2_bounded_prefix_ranking_strict,
            _dynamic_pred_exp_bitlength_or_poly_num_reverse_syracuse,
            _dynamic_pred_mod24_1_low_sylow_2_3_5_suffices,
            _dynamic_pred_phi2_on_cousin_diamond9_outside_cones4to9,
            _dynamic_pred_subcritical_dyadic_cell_single_leaf,
            _dynamic_pred_twobase_9x9_t3u3_all_coprime_3w_lt_2k_pos,
            _dynamic_pred_twobase_9x9_t3u3_undilated_mersenne_div,
            cousin_diamond2_phi,
            cousin_diamond8_step_q6,
            cousin_diamond9_block_return,
            cousin_diamond9_step_int,
            cousin_diamond9_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond8_cone9,
            is_diamond9_cone10,
            laurent_twobase_9x9_t3u3_det_matrix,
            laurent_twobase_9x9_t3u3_det_u1_closed,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # Boundary, closed-form, universal non-vanishing, cone positivity, & outer sign-flip on 9x9 T3U3
        for w_e, k_e in ((0, 0), (0, 3), (3, 0), (1, 1), (1, 3), (2, 3), (3, 5), (5, 8)):
            self.assertEqual(
                laurent_twobase_9x9_t3u3_det_matrix(w_e, k_e, 1),
                laurent_twobase_9x9_t3u3_det_u1_closed(w_e, k_e),
            )
        self.assertEqual(laurent_twobase_9x9_t3u3_det_matrix(0, 0, 1), 0)
        self.assertEqual(laurent_twobase_9x9_t3u3_det_matrix(1, 3, 1), -6_089_090_328)
        self.assertEqual(laurent_twobase_9x9_t3u3_det_matrix(1, 2, 1), 5_750_784)
        self.assertEqual(laurent_twobase_9x9_t3u3_det_matrix(2, 3, 1), 39_825_000)
        self.assertEqual(laurent_twobase_9x9_t3u3_det_matrix(3, 5, 1), 933_604_056)
        self.assertEqual(laurent_twobase_9x9_t3u3_det_matrix(5, 8, 1), 2_880_700_416)
        self.assertNotEqual(laurent_twobase_9x9_t3u3_det_matrix(3, 5, 2), 0)
        for w_c, k_c in ((3, 5), (5, 8), (17, 27), (41, 65), (306, 485)):
            self.assertGreater(laurent_twobase_9x9_t3u3_det_u1_closed(w_c, k_c), 0)

        # Boundary & 7-tier cascade checks for T_diamond9 and Cone 10
        self.assertFalse(is_diamond9_cone10(268_189_389))
        self.assertFalse(is_diamond9_cone10(805_060_300))
        self.assertTrue(is_diamond9_cone10(805_060_301))  # 2^28 * 3 - 246067 (minimal Cone 10)
        self.assertFalse(is_diamond9_cone10((1 << 28) * 15 - 246_067))  # coprime23 == 5 != 1
        self.assertEqual(cousin_diamond9_step_int(805_060_301), 301_897_613)
        self.assertTrue(is_diamond8_cone9(301_897_613))
        self.assertEqual(cousin_diamond9_block_return(805_060_301), (18, 1))
        y_c9 = cousin_diamond9_step_int(1_610_366_669)
        self.assertEqual(y_c9, 603_887_501)
        self.assertTrue(is_diamond8_cone9(y_c9))
        self.assertGreater(cousin_diamond2_phi(y_c9), cousin_diamond2_phi(1_610_366_669))
        self.assertEqual(cousin_diamond9_step_int(603_887_501), 226_457_813)
        self.assertEqual(cousin_diamond9_step_int(226_457_813), 5_307_605)
        self.assertEqual(cousin_diamond9_step_int(5_307_605), 124_397)
        self.assertEqual(cousin_diamond9_step_int(124_397), 46_649)
        self.assertEqual(cousin_diamond9_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond9_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond9_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond9_block_return(1_610_366_669), (17, 1))
        self.assertEqual(cousin_diamond9_step_int(-1), -1)
        self.assertEqual(cousin_diamond9_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond9_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        # Non-integer Q_(6)^+ rationals (including 805060301/7 and 1610366669/7) ALWAYS bypass Cone 10
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond9_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 805_060_301, 1_610_366_669, 805_060_301 * den - 246_067 * den + 1):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond9_step_q6(f_q6),
                        cousin_diamond8_step_q6(f_q6),
                    )

        # Error-path validation across all Wave 12 primitives
        for bad_args3 in ((-1, 2, 1), (2, -1, 1), (2, 3, 0), (True, 3, 1), (2, 3, False), (2.5, 3, 1)):
            with self.assertRaises(ValueError):
                laurent_twobase_9x9_t3u3_det_matrix(*bad_args3)  # type: ignore[arg-type]
        for bad_args2 in ((-1, 2), (2, -1), (True, 3), (2, False), (2.5, 3), ("2", 3)):
            with self.assertRaises(ValueError):
                laurent_twobase_9x9_t3u3_det_u1_closed(*bad_args2)  # type: ignore[arg-type]
        for bad_x in (True, False, 2.5, "1610366669"):
            with self.assertRaises(ValueError):
                is_diamond9_cone10(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond9_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond9_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond9_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond9_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond9_step_q6(bad_frac)

        # Synthetic witness-bank check on all 6 Wave 12 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_EXP_BL_M5_10_3",
                    "seed": 3,
                    "next_compressed": 5,  # 5 % 3 == 2: 1/16 + 1/4 = 5/16 > 1/8!
                    "exp_base2_even_preimage": 10,
                    "kills_mechanisms": ["exp_bl"],
                },
                {
                    "witness_id": "SYNTH_DP2_M1_M3_13111_TO_11063",
                    "seed": 13_111,  # (2^16 + 19)//5 -> 11063 preserves 11 LSB bits!
                    "dp2_m1_step3_drained_odd": 11_063,
                    "dp2_m1_preserved_lsb_bits": 11,
                    "kills_mechanisms": ["dp2_prefix"],
                },
                {
                    "witness_id": "SYNTH_DP2_M1_29_M3_13113_TO_11065",
                    "seed": 13_113,  # (2^16 + 29)//5 -> 11065 preserves 11 LSB bits!
                    "dp2_m1_29_step3_drained_odd": 11_065,
                    "dp2_m1_29_preserved_lsb_bits": 11,
                    "kills_mechanisms": ["dp2_prefix"],
                },
                {
                    "witness_id": "SYNTH_D9_CONE10_K31_M1",
                    "seed": 3 * (1 << 31) - 246_067,  # 6442204877: Cone 10 jumps Phi_2 upward into Cone 9!
                    "kills_mechanisms": ["phi2_on_diamond9"],
                },
                {
                    "witness_id": "SYNTH_DYADIC_SUBCRIT_M10_L9_W5_1073_VS_1075",
                    "seed": 1_073,
                    "core_word": [1, 0, 1, 0, 0, 0, 1, 1, 1],
                    "dyadic_subcrit_window_m": 10,
                    "dyadic_subcrit_partner_word": [1, 1, 0, 0, 1, 0, 0, 1, 1],
                    "kills_mechanisms": ["subcrit_single_leaf"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_MOD24_1_ESCAPE_1129",
                    "W": 3,
                    "K": 5,
                    "gap_sign": 1,
                    "mod24_1_23sylow_escape_prime": 1_129,  # 1129 % 24 == 1, gcd(ord_2, ord_{3/2}) == 47
                    "kills_mechanisms": ["mod24_1_low_sylow"],
                },
                {
                    "witness_id": "SYNTH_T3U3_9X9_OUTER_NEG_2_7",
                    "W": 2,
                    "K": 7,
                    "gap_sign": 1,
                    "laurent_twobase_9x9_t3u3_u1_det": -26_703_748_276_920,
                    "kills_mechanisms": ["t3u3_9x9_outer_pos"],
                },
                {
                    "witness_id": "SYNTH_T3U3_9X9_U7_M127_NONDIV_5_8",
                    "W": 5,
                    "K": 8,
                    "gap_sign": 1,
                    "laurent_twobase_9x9_t3u3_u7_mersenne": 127,
                    "kills_mechanisms": ["t3u3_9x9_undilated_mersenne"],
                },
            ]
            synth_p = Path(tmpdir) / "synth_w12.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthExpBL", _dynamic_pred_exp_bitlength_or_poly_num_reverse_syracuse,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_EXP_BL_M5_10_3"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthDP2Pref", _dynamic_pred_dp2_bounded_prefix_ranking_strict,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_DP2_M1_M3_13111_TO_11063"))
            self.assertEqual(g2["failure_count"], 2)
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD9", _dynamic_pred_phi2_on_cousin_diamond9_outside_cones4to9,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D9_CONE10_K31_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthSubcritCell", _dynamic_pred_subcritical_dyadic_cell_single_leaf,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(
                g4["minimal_failure"],
                ("z_pos_high_glide", "SYNTH_DYADIC_SUBCRIT_M10_L9_W5_1073_VS_1075"),
            )
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthMod24Eq1", _dynamic_pred_mod24_1_low_sylow_2_3_5_suffices,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("log2_3_convergents", "SYNTH_MOD24_1_ESCAPE_1129"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "Synth9x9T3U3", _dynamic_pred_twobase_9x9_t3u3_all_coprime_3w_lt_2k_pos,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("log2_3_convergents", "SYNTH_T3U3_9X9_OUTER_NEG_2_7"))
            g7 = evaluate_hypothesis_against_witness_bank(
                "Synth9x9T3U3U7", _dynamic_pred_twobase_9x9_t3u3_undilated_mersenne_div,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g7["minimal_failure"], ("log2_3_convergents", "SYNTH_T3U3_9X9_U7_M127_NONDIV_5_8"))

            # Verify primary ground-truth corruption detection across all 10 new Wave 12 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_OMIT_R3_M1_19_OVER_5_PREFIX_823_TO_695", "dp2_m1_step3_drained_odd", 697),
                ("z_pos_high_glide", "ZPOS_DP2_M1_29_OVER_5_R3_FIRING_PREFIX_825_TO_697", "dp2_m1_29_step3_drained_odd", 695),
                ("z_pos_high_glide", "ZPOS_EXP_BITLENGTH_BASE2_COLLAPSE_8_AND_REVERSE_SYRACUSE", "exp_base2_target_sum", "3/32"),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND9_CONE10_1610366669_JUMP", "cousin_diamond9_steps_to_1", 16),
                ("z_pos_high_glide", "ZPOS_DYADIC_SUBCRIT_CELL_MULTI_LEAF_369_VS_373", "dyadic_subcrit_partner_seed", 375),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND9_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND9_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "RECIPROCITY_MOD24_1_SYLOW_ESCAPE_457_AND_P3", "mod24_1_23sylow_escape_ord32", 19),
                ("log2_3_convergents", "LAURENT_TWOBASE_9X9_T3U3_OUTER_FLIP_1_3_AND_CONVERGENT_POS", "laurent_twobase_9x9_t3u3_u1_det", 1),
                ("log2_3_convergents", "LAURENT_TWOBASE_9X9_T3U3_U7_MERSENNE_127_NONDIV_3_5", "laurent_twobase_9x9_t3u3_u7_mod127", 0),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w12_all10.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 12 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_OMIT_R3_M1_19_OVER_5_PREFIX_823_TO_695", "dp2_m1_preserved_lsb_bits", 8),
                ("z_pos_high_glide", "ZPOS_DP2_M1_29_OVER_5_R3_FIRING_PREFIX_825_TO_697", "dp2_m1_29_step2_odd", 927),
                ("z_pos_high_glide", "ZPOS_EXP_BITLENGTH_BASE2_COLLAPSE_8_AND_REVERSE_SYRACUSE", "reverse_syracuse_m2_end", 63),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND9_CONE10_1610366669_JUMP", "cousin_diamond9_next", 603_887_499),
                ("z_pos_high_glide", "ZPOS_DYADIC_SUBCRIT_CELL_MULTI_LEAF_369_VS_373", "dyadic_subcrit_carry_diff", 162),
                ("log2_3_convergents", "RECIPROCITY_MOD24_1_SYLOW_ESCAPE_457_AND_P3", "mod24_1_p3_cubic_coset", 1),
                ("log2_3_convergents", "LAURENT_TWOBASE_9X9_T3U3_OUTER_FLIP_1_3_AND_CONVERGENT_POS", "t3u3_cone_pos_3_5_det", -933_604_056),
                ("log2_3_convergents", "LAURENT_TWOBASE_9X9_T3U3_U7_MERSENNE_127_NONDIV_3_5", "laurent_twobase_9x9_t3u3_u2_det", 0),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w12_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

    def test_wave12_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 63)
        self.assertGreaterEqual(res["theorems_audited"], 2314)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 615)
        self.assertTrue(any(Path(p).name == "Wave12WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave12WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w12_theorems = (
            "natMatMul_commutator_diag_eq",
            "allGe4MBool_sound",
            "checkAllRulesShapeBool_sound",
            "twosided_c39_c78_affine1d_and_coord_monotone_impossibility",
            "twosided_c39_c78_zero_diag_non_unitriangular_impossibility",
            "leftAnchoredDP2_r_free_terminates",
            "m1_19_over_5_823_and_4919_omit_r3_cert",
            "left_anchored_dp2_m1_bounded_prefix_impossibility",
            "m1_29_over_5_825_r3_firing_dp2_contrast",
            "laurent_general_order_T_confluent_divisibility",
            "laurent_rank3_order_T_u3_confluent_divisibility",
            "laurent_4x4_multi_u_zero_multiplicity_le_one",
            "laurent_9x9_t3u3_factorization_nonzero_and_cone_positivity",
            "powModFast_eq",
            "exact_prime_sylow_order_lock_biconditional",
            "mod24_1_quarter_totient_457_601_and_p3_certs",
            "m_block_companion_prime_quotient_cascades",
            "pure_exp_bitlength_all_base_m8_collapse",
            "eventual_exp_bitlength_critical_base_impossibility",
            "eventual_poly_num_any_exp_base_bitlength_impossibility",
            "cousinDiamond9StepInt_ofNat_eq",
            "cousin_diamond9_outside_cones4to10_strict_descent",
            "not_cone10_of_mod3_ne_2",
            "not_cone10_six_mul_pow9_sub1",
            "cousin_diamond9_cones4to10_exact_return",
            "cousin_diamond9_global_convergence",
            "cousin_diamond9_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond9_q6_noninteger_avoids_cone10",
            "invMod268435456Odd_mul_and_q6_nat_agreement",
            "cousin_diamond9_counter_model_separation",
            "markovShift_mod486_bijection_and_six_ones_243_lock",
            "dyadic_window_equal_shift_carry_spread_and_subcrit_split",
            "dyadic_window_surviving_leaves_mod486_fiber_and_27_prefix_occupancy",
        )
        for thm in w12_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        for axfree_thm in (
            "allGe4MBool_sound",
            "m1_19_over_5_823_and_4919_omit_r3_cert",
            "not_cone10_of_mod3_ne_2",
            "cousin_diamond9_counter_model_separation",
        ):
            self.assertEqual(ax_map[axfree_thm], [], f"Expected [] axioms on {axfree_thm}")

        for choice_free_thm in (
            "natMatMul_commutator_diag_eq",
            "checkAllRulesShapeBool_sound",
            "leftAnchoredDP2_r_free_terminates",
            "powModFast_eq",
            "exact_prime_sylow_order_lock_biconditional",
            "mod24_1_quarter_totient_457_601_and_p3_certs",
            "m_block_companion_prime_quotient_cascades",
            "pure_exp_bitlength_all_base_m8_collapse",
            "eventual_exp_bitlength_critical_base_impossibility",
            "not_cone10_six_mul_pow9_sub1",
            "cousin_diamond9_q6_noninteger_avoids_cone10",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[choice_free_thm],
                f"Expected choice-free proof on {choice_free_thm}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 12 Lean modules
        for w12_mod in ("Wave12WholeSpaceCore.lean", "Wave12WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w12_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w12_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w12_mod}: {import_lines}",
            )

        w12_src = (
            (pkg_dir / "CollatzFormal/Wave12WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave12WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w12_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w12_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w12_src)
        self.assertEqual(len(doc_matches), 29)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave12WholeSpaceCore.lean",
            "CollatzFormal/Wave12WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w12_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave12_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 12 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond9=True, D=True", out)
        self.assertLess(
            out.index("[Wave 11 Whole-Space Proof Loop]"),
            out.index("[Wave 12 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 12 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w12 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 93,
            "witness_bank_falsified_count": 40,
            "witness_bank_ground_truth_verified": True,
            "front_a_nonparikh_omit_r3_and_dp2_m1_prefix": {
                "commutator_diag_lock_and_2d_sharpness_verified": True,
                "c39_c78_affine1d_diag_and_unitriangular_collapse_verified": False,
                "dp2_r_free_termination_and_m1_19_over_5_prefix_verified": True,
            },
            "front_b_confluent_t_sq_9x9_and_mod24_1_sylow": {
                "confluent_general_order_t_and_4x4_multiu_verified": True,
                "laurent_9x9_t3u3_closed_form_f61_and_cone_pos_verified": False,
                "mod24_1_exact_sylow_biconditional_and_mblock_cascades_verified": True,
            },
            "front_c_exp_bitlength_and_diamond9": {
                "exp_bitlength_critical_base_and_reverse_syracuse_verified": False,
                "cousin_diamond9_outside_cones4to10_descent_verified": True,
                "cousin_diamond9_cone10_7tier_cascade_verified": False,
                "cousin_diamond9_countermodels_verified": True,
            },
            "front_d_markov_mod486_and_cell_occupancy": {
                "markov_mod486_bijection_and_243_lock_verified": False,
                "markov_mod486_surviving_leaves_and_fiber_equidist_verified": True,
                "equal_shift_carry_spread_and_summed_occupancy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave12_whole_space_campaign",
            return_value=failed_w12,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond9=False, D=False", buf_fail.getvalue())


class TestWave13WholeSpaceCampaign(unittest.TestCase):
    """End-to-end verification of Wave 13 whole-space red-team, Lean 4 kernel, & CLI gates."""

    def test_wave13_whole_space_campaign_and_witness_bank(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w13_front_a_fullrank_d2_and_coupled_dp2,
            audit_w13_front_b_second_order_confluent_6x6_zeros_and_brox_squeeze,
            audit_w13_front_c_cube_root2_mod3k_spine_and_diamond10,
            audit_w13_front_d_markov_mod1458_and_lower_bound_occupancy,
            load_witness_bank,
            run_wave13_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )
        from collatz_analysis.formal_proofs import generate_full_proof_suite_report

        self.assertEqual(ca.__all__, sorted(ca.__all__))
        for exported_sym in (
            "mod9_cube_root2_branch_next",
            "is_diamond10_cone11",
            "cousin_diamond10_step_int",
            "cousin_diamond10_step_q6",
            "cousin_diamond10_block_return",
            "audit_w13_front_a_fullrank_d2_and_coupled_dp2",
            "audit_w13_front_b_second_order_confluent_6x6_zeros_and_brox_squeeze",
            "audit_w13_front_c_cube_root2_mod3k_spine_and_diamond10",
            "audit_w13_front_d_markov_mod1458_and_lower_bound_occupancy",
            "run_wave13_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")
            self.assertIn(exported_sym, ca.__all__)

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 44)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 20)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 13)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 22)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 103)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 44)
        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W13_H1_NONTRI_D2_C39_C78_AND_FINITE_FEATURE_L_TO_R_DP2",
            "W13_H2_SQUARE_ROW_VANDERMONDE_AND_UNROTATED_BROX_SQUEEZE",
            "W13_H3_CUBE_ROOT_2_CRITICAL_BASE_AND_MOD3K_EVEN_SPINE_CEILING",
            "W13_H4_ALL_SCALE_DYADIC_NONEMPTINESS_AT_M5_GAP",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 103)
        self.assertEqual(truth["failed_witness_ids"], ())

        w13 = run_wave13_whole_space_campaign()
        self.assertTrue(w13["passed"])
        self.assertEqual(w13["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w13["universality_gate_passed"])
        self.assertGreaterEqual(w13["witness_bank_total_entries"], 103)
        self.assertGreaterEqual(w13["witness_bank_falsified_count"], 44)

        fa = audit_w13_front_a_fullrank_d2_and_coupled_dp2()
        self.assertTrue(fa["pos_subdiag_commutator_lock_and_det_drop_verified"])
        self.assertTrue(fa["c39_c78_lowertri_posdiag_and_unitdiag_nontri_collapse_verified"])
        self.assertTrue(fa["dp2_r_carrying_syracuse_no_1_2_cycles_and_finite_feature_verified"])

        fb = audit_w13_front_b_second_order_confluent_6x6_zeros_and_brox_squeeze()
        self.assertTrue(fb["second_order_confluent_and_rect_vs_square_row_verified"])
        self.assertTrue(fb["laurent_6x6_t3u2_complete_zero_locus_and_multiu_verified"])
        self.assertTrue(fb["mblock_brox_carry_bound_and_cross_block_squeeze_verified"])

        fc = audit_w13_front_c_cube_root2_mod3k_spine_and_diamond10()
        self.assertTrue(fc["cube_root2_critical_base_and_mod3k_spine_verified"])
        self.assertTrue(fc["cousin_diamond10_outside_cones4to11_descent_verified"])
        self.assertTrue(fc["cousin_diamond10_cone11_8tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond10_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond10_countermodels_verified"])

        fd = audit_w13_front_d_markov_mod1458_and_lower_bound_occupancy()
        self.assertTrue(fd["markov_mod1458_bijection_and_729_lock_verified"])
        self.assertTrue(fd["len10_automatic_weight7_and_mod1458_fiber_verified"])
        self.assertTrue(fd["dyadic_m5_gap_and_constructive_lower_bound_verified"])

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave13_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave13_whole_space_campaign"]["passed"])

    def test_wave13_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_all_scale_m_ge_4_dyadic_nonempty,
            _dynamic_pred_cube_root2_base_5_4_or_mod3k_beats_64k,
            _dynamic_pred_dp2_finite_feature_and_det_monotonicity,
            _dynamic_pred_phi2_on_cousin_diamond10_outside_cones4to10,
            _dynamic_pred_square_9x9_row_wu_mersenne_div,
            _dynamic_pred_unrotated_2block_brox_h0_lt_3d,
            cousin_diamond2_phi,
            cousin_diamond9_step_q6,
            cousin_diamond10_block_return,
            cousin_diamond10_step_int,
            cousin_diamond10_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond9_cone10,
            is_diamond10_cone11,
            load_witness_bank,
            mod9_cube_root2_branch_next,
            verify_witness_bank_ground_truth,
        )

        # Verify mod9_cube_root2_branch_next across all 6 residues mod 9 and base 5/4 collapse
        cmod9_tbl = {1: 1, 2: 2, 4: 1, 5: 1, 7: 2, 8: 4}
        wf_54 = lambda n_v: (1, max(1, (5 ** n_v.bit_length()) // (4 ** n_v.bit_length())))
        self.assertEqual(mod9_cube_root2_branch_next(wf_54, 5), 13)
        self.assertEqual(mod9_cube_root2_branch_next(wf_54, 13), 17)
        for x_mod in (5, 7, 8, 10, 11, 13, 14, 16, 17):
            for wf_test in (wf_54, lambda n_v: (n_v, 1), lambda _n: (1, 1)):
                y_nx = mod9_cube_root2_branch_next(wf_test, x_mod)
                self.assertGreater(y_nx, x_mod)
                self.assertNotEqual(y_nx % 3, 0)
                self.assertLessEqual(cmod9_tbl[y_nx % 9] * y_nx, 8 * cmod9_tbl[x_mod % 9] * x_mod)

        # Boundary & 8-tier cascade checks for T_diamond10 and Cone 11
        self.assertFalse(is_diamond10_cone11(2_146_827_469))
        self.assertFalse(is_diamond10_cone11(6_441_794_764))
        self.assertTrue(is_diamond10_cone11(6_441_794_765))  # 2^31 * 3 - 656179 (minimal Cone 11)
        self.assertFalse(is_diamond10_cone11((1 << 31) * 15 - 656_179))  # coprime23 == 5 != 1
        self.assertEqual(cousin_diamond10_step_int(6_441_794_765), 2_415_673_037)
        self.assertTrue(is_diamond9_cone10(2_415_673_037))
        self.assertEqual(cousin_diamond10_block_return(6_441_794_765), (20, 1))
        y_c10 = cousin_diamond10_step_int(25_769_147_597)
        self.assertEqual(y_c10, 9_663_430_349)
        self.assertTrue(is_diamond9_cone10(y_c10))
        self.assertGreater(cousin_diamond2_phi(y_c10), cousin_diamond2_phi(25_769_147_597))
        self.assertEqual(cousin_diamond10_step_int(9_663_430_349), 3_623_786_381)
        self.assertEqual(cousin_diamond10_step_int(3_623_786_381), 1_358_919_893)
        self.assertEqual(cousin_diamond10_step_int(1_358_919_893), 31_849_685)
        self.assertEqual(cousin_diamond10_step_int(31_849_685), 746_477)
        self.assertEqual(cousin_diamond10_step_int(746_477), 279_929)
        self.assertEqual(cousin_diamond10_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond10_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond10_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond10_block_return(25_769_147_597), (20, 1))
        self.assertEqual(cousin_diamond10_step_int(-1), -1)
        self.assertEqual(cousin_diamond10_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond10_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        # Non-integer Q_(6)^+ rationals (including 6441794765/7 and 25769147597/7) ALWAYS bypass Cone 11
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond10_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 6_441_794_765, 25_769_147_597, 6_441_794_765 * den - 656_179 * den + 1):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond10_step_q6(f_q6),
                        cousin_diamond9_step_q6(f_q6),
                    )
        for n_int in (1, 2, 3, 27, 6_441_794_765, 25_769_147_597):
            self.assertEqual(cousin_diamond10_step_q6(Fraction(n_int, 1)), Fraction(cousin_diamond10_step_int(n_int), 1))

        # Error-path validation across all Wave 13 primitives
        with self.assertRaises(ValueError):
            mod9_cube_root2_branch_next("not_callable", 5)  # type: ignore[arg-type]
        for bad_br_x in (0, 4, 6, 9, -5, True, False, 5.5):
            with self.assertRaises(ValueError):
                mod9_cube_root2_branch_next(wf_54, bad_br_x)  # type: ignore[arg-type]
        for bad_wf in (lambda _n: (0, 1), lambda _n: (1, 0), lambda _n: (True, 1), lambda _n: (1,)):
            with self.assertRaises(ValueError):
                mod9_cube_root2_branch_next(bad_wf, 5)
        for bad_x in (True, False, 2.5, "25769147597"):
            with self.assertRaises(ValueError):
                is_diamond10_cone11(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond10_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond10_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond10_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond10_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond10_step_q6(bad_frac)

        # Synthetic witness-bank check on all 6 Wave 13 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_DET_DROP_3_3_VS_3_0_0_3",
                    "seed": 63,
                    "det_nonmonotone_lhs": [3, 3, 3, 3],
                    "det_nonmonotone_rhs": [3, 0, 0, 3],  # det 0 < det 9!
                    "kills_mechanisms": ["det_mono"],
                },
                {
                    "witness_id": "SYNTH_BASE_5_4_K3_COLLAPSE",
                    "seed": 4,
                    "base_5_4_collapse_k": 3,
                    "kills_mechanisms": ["cube_root2"],
                },
                {
                    "witness_id": "SYNTH_D10_CONE11_K35_M1",
                    "seed": 3 * (1 << 35) - 656_179,  # Cone 11 jumps Phi_2 upward into Cone 10!
                    "cousin_diamond10_next": (9 * (1 << 35) - 3 * 656_179 + 1) // 8,
                    "kills_mechanisms": ["phi2_on_diamond10"],
                },
                {
                    "witness_id": "SYNTH_DYADIC_M5_GAP",
                    "seed": 47,
                    "dyadic_m5_empty_window": 5,
                    "kills_mechanisms": ["m5_gap"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_UNROT_2BLOCK_1_2_AND_7_2",
                    "spiral_params": [1, 2, 7, 2],  # W=8, K=12, D=4096-6561<0 ignored; use (1,4,5,2): W=6, K=12, D=3367!
                    "denom_gap": (1 << 12) - (3**6),  # 3367 (not div by 3)
                    "brox_h0": (3**5) * 15 + 16 * 3 * 3,  # 3645 + 144 = 3789 (wait: 3367*3 = 10101; use (1,6,5,2): D=15655, H_0=3^5*63 + ... = 15309; use (1,2,6,2): W=7, K=11, D=2048-2187<0; use (1,2,4,2): W=5, K=9, D=269, H_0=3^4*3+4*3*3=279? Wait: 2^6*3=192, 243+192=435 < 807; use (1,2,7,4): W=8, K=14, D=9823, H_0=3^7*3 + 2^9*15 = 6561 + 7680 = 14241; use (1,2,9,4): W=10, K=16, D=6487, H_0=3^9*3 + 2^11*15 = 59049 + 30720 = 89769 > 3 * 6487 = 19461!)
                    "kills_mechanisms": ["unrot_brox"],
                }
            ]
            synth_bank["domains"]["m1_q2_pos"][0]["spiral_params"] = [1, 2, 9, 4]
            synth_bank["domains"]["m1_q2_pos"][0]["denom_gap"] = (1 << 16) - (3**10)  # 6487
            synth_bank["domains"]["m1_q2_pos"][0]["brox_h0"] = (3**9) * 3 + (1 << 11) * 15  # 89769 > 3*6487
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_9X9_ROW_M0_NONDIV_31_AT_5_8",
                    "W": 5,
                    "K": 8,
                    "laurent_9x9_row_wu_mersenne": 31,
                    "kills_mechanisms": ["row_9x9"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w13.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthDet", _dynamic_pred_dp2_finite_feature_and_det_monotonicity,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_DET_DROP_3_3_VS_3_0_0_3"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthCubeRoot2", _dynamic_pred_cube_root2_base_5_4_or_mod3k_beats_64k,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_BASE_5_4_K3_COLLAPSE"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD10", _dynamic_pred_phi2_on_cousin_diamond10_outside_cones4to10,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D10_CONE11_K35_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthM5Gap", _dynamic_pred_all_scale_m_ge_4_dyadic_nonempty,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_DYADIC_M5_GAP"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthUnrotBrox", _dynamic_pred_unrotated_2block_brox_h0_lt_3d,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_UNROT_2BLOCK_1_2_AND_7_2"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthRow9x9", _dynamic_pred_square_9x9_row_wu_mersenne_div,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("log2_3_convergents", "SYNTH_9X9_ROW_M0_NONDIV_31_AT_5_8"))

            # Verify primary ground-truth corruption detection across all 8 new Wave 13 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_DP2_COUPLED_MERSENNE_511_AND_DET_DROP", "dp2_coupled_end_odd", 13_123),
                ("z_pos_high_glide", "ZPOS_MOD3K_EVEN_SPINE_4_AND_BASE_5_4_COLLAPSE", "base_5_4_collapse_xk", 19),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND10_CONE11_25769147597_JUMP", "cousin_diamond10_steps_to_1", 19),
                ("z_pos_high_glide", "ZPOS_DYADIC_M5_EMPTY_WINDOW_VS_M4_27_AND_M6_111_127", "dyadic_m6_surviving_leaves", [111]),
                ("m1_q2_pos", "M1_ASYMMETRIC_2BLOCK_BROX_Q0_GT_3_AT_1_2_AND_5_2", "brox_h0", 1_115),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND10_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND10_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_9X9_T3U3_ROW_M0_NONDIV_7_AT_3_5", "laurent_9x9_m0_u1_mod7", 0),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w13_all8.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 13 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_DP2_COUPLED_MERSENNE_511_AND_DET_DROP", "det_nonmonotone_lhs", [2, 0, 0, 2]),
                ("z_pos_high_glide", "ZPOS_MOD3K_EVEN_SPINE_4_AND_BASE_5_4_COLLAPSE", "even_spine_2step_64x", [4, 16, 256, 1024, 8192]),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND10_CONE11_25769147597_JUMP", "cousin_diamond10_next", 9_663_430_347),
                ("z_pos_high_glide", "ZPOS_DYADIC_M5_EMPTY_WINDOW_VS_M4_27_AND_M6_111_127", "dyadic_m5_empty_window", 4),
                ("m1_q2_pos", "M1_ASYMMETRIC_2BLOCK_BROX_Q0_GT_3_AT_1_2_AND_5_2", "brox_h1", 35),
                ("log2_3_convergents", "LAURENT_9X9_T3U3_ROW_M0_NONDIV_7_AT_3_5", "laurent_6x6_t2u3_m0_u1_div_49", False),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w13_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # Verify negative Int^(2x2) matrices, non-bool garbage, and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_DP2_COUPLED_MERSENNE_511_AND_DET_DROP",
                    {"det_nonmonotone_lhs": [-1, 0, 0, -1], "det_nonmonotone_rhs": [-5, 0, 0, -5]},
                    (),
                ),
                (
                    "log2_3_convergents",
                    "LAURENT_9X9_T3U3_ROW_M0_NONDIV_7_AT_3_5",
                    {"laurent_6x6_t2u3_m0_u1_div_49": "garbage_string"},
                    (),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_MOD3K_EVEN_SPINE_4_AND_BASE_5_4_COLLAPSE",
                    {},
                    ("base_5_4_collapse_xk",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_M5_EMPTY_WINDOW_VS_M4_27_AND_M6_111_127",
                    {},
                    ("dyadic_m6_surviving_leaves",),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w13_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # Verify dynamic predicate edge cases (negative matrices, pure DP2 chain, pure spine, forged Brox, m > 12)
            self.assertTrue(
                _dynamic_pred_dp2_finite_feature_and_det_monotonicity(
                    "z_pos_high_glide",
                    {"det_nonmonotone_lhs": [-1, 0, 0, -1], "det_nonmonotone_rhs": [-5, 0, 0, -5]},
                )
            )
            self.assertFalse(
                _dynamic_pred_dp2_finite_feature_and_det_monotonicity(
                    "z_pos_high_glide",
                    {"seed": 511, "dp2_coupled_chain_steps": 8, "dp2_coupled_end_odd": 13_121},
                )
            )
            self.assertTrue(
                _dynamic_pred_dp2_finite_feature_and_det_monotonicity(
                    "z_pos_high_glide",
                    {"seed": 511, "dp2_coupled_chain_steps": 7},
                )
            )
            self.assertFalse(
                _dynamic_pred_cube_root2_base_5_4_or_mod3k_beats_64k(
                    "z_pos_high_glide",
                    {"seed": 4, "even_spine_2step_64x": [4, 16, 256, 1024, 16384]},
                )
            )
            self.assertTrue(
                _dynamic_pred_cube_root2_base_5_4_or_mod3k_beats_64k(
                    "z_pos_high_glide",
                    {"seed": 6, "base_5_4_collapse_k": 2},
                )
            )
            self.assertTrue(
                _dynamic_pred_unrotated_2block_brox_h0_lt_3d(
                    "m1_q2_pos",
                    {"spiral_params": [1, 2, 5, 2], "denom_gap": 295, "brox_h0": 999999},
                )
            )
            for m_nonempty in (4, 6, 15, 19, 25, 100):
                self.assertTrue(
                    _dynamic_pred_all_scale_m_ge_4_dyadic_nonempty(
                        "z_pos_high_glide", {"dyadic_m5_empty_window": m_nonempty}
                    ),
                    f"Expected non-empty surviving Mod373248 window at M = {m_nonempty}",
                )
            self.assertFalse(
                _dynamic_pred_all_scale_m_ge_4_dyadic_nonempty(
                    "z_pos_high_glide", {"dyadic_m5_empty_window": 5}
                )
            )

    def test_wave13_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 65)
        self.assertGreaterEqual(res["theorems_audited"], 2368)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 618)
        self.assertTrue(any(Path(p).name == "Wave13WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave13WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w13_theorems = (
            "natMat2_pos_subdiag_commutator_lock",
            "twosided_c39_c78_lowertri_posdiag_and_unitdiag_nontri_impossibility",
            "leftAnchoredDP2_r_carrying_syracuse_and_no_1_2_cycles",
            "leftAnchoredDP2_finite_feature_impossibility",
            "m1_dp2_mod_p_and_mersenne_511_cert",
            "laurent_rank3_second_order_confluent_and_reduced_bound",
            "laurent_rect_6x6_t2u3_row_vandermonde_divisibility",
            "laurent_6x6_t3u2_complete_zero_locus_and_multiu_le_one",
            "m_block_brox_carry_bound_and_cross_block_squeeze",
            "eventual_exp_bitlength_cube_root_two_impossibility",
            "mod3k_even_spine_64k_minimax_floor",
            "eventual_exp_num_quad_exp_den_bitlength_impossibility",
            "cousinDiamond10StepInt_ofNat_eq",
            "cousin_diamond10_outside_cones4to11_strict_descent",
            "not_cone11_of_mod3_ne_2",
            "not_cone11_six_mul_pow9_sub1",
            "cousin_diamond10_cones4to11_exact_return",
            "cousin_diamond10_global_convergence",
            "cousin_diamond10_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond10_q6_noninteger_avoids_cone11",
            "invMod2147483648Odd_mul_and_q6_nat_agreement",
            "cousin_diamond10_counter_model_separation",
            "markovShift_mod1458_bijection_and_len10_weight7_lock",
            "dyadic_m5_empty_window_and_m4_m6_certs",
            "dyadic_window_constructive_lower_bound_unbounded_occupancy",
        )
        for thm in w13_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        for axfree_thm in (
            "m1_dp2_mod_p_and_mersenne_511_cert",
            "not_cone11_of_mod3_ne_2",
            "cousin_diamond10_counter_model_separation",
        ):
            self.assertEqual(ax_map[axfree_thm], [], f"Expected [] axioms on {axfree_thm}")

        for choice_free_thm in (
            "natMat2_pos_subdiag_commutator_lock",
            "leftAnchoredDP2_r_carrying_syracuse_and_no_1_2_cycles",
            "leftAnchoredDP2_finite_feature_impossibility",
            "m_block_brox_carry_bound_and_cross_block_squeeze",
            "eventual_exp_bitlength_cube_root_two_impossibility",
            "mod3k_even_spine_64k_minimax_floor",
            "not_cone11_six_mul_pow9_sub1",
            "cousin_diamond10_q6_noninteger_avoids_cone11",
            "cousin_diamond10_even9_spine_drain",
            "dyadic_m5_empty_window_and_m4_m6_certs",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[choice_free_thm],
                f"Expected choice-free proof on {choice_free_thm}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 13 Lean modules
        for w13_mod in ("Wave13WholeSpaceCore.lean", "Wave13WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w13_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w13_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w13_mod}: {import_lines}",
            )

        w13_src = (
            (pkg_dir / "CollatzFormal/Wave13WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave13WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w13_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w13_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w13_src)
        self.assertEqual(len(doc_matches), 24)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave13WholeSpaceCore.lean",
            "CollatzFormal/Wave13WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w13_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave13_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 13 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond10=True, D=True", out)
        self.assertLess(
            out.index("[Wave 12 Whole-Space Proof Loop]"),
            out.index("[Wave 13 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 13 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w13 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 103,
            "witness_bank_falsified_count": 44,
            "witness_bank_ground_truth_verified": True,
            "front_a_fullrank_d2_and_coupled_dp2": {
                "pos_subdiag_commutator_lock_and_det_drop_verified": True,
                "c39_c78_lowertri_posdiag_and_unitdiag_nontri_collapse_verified": False,
                "dp2_r_carrying_syracuse_no_1_2_cycles_and_finite_feature_verified": True,
            },
            "front_b_second_order_confluent_6x6_zeros_and_brox_squeeze": {
                "second_order_confluent_and_rect_vs_square_row_verified": True,
                "laurent_6x6_t3u2_complete_zero_locus_and_multiu_verified": False,
                "mblock_brox_carry_bound_and_cross_block_squeeze_verified": True,
            },
            "front_c_cube_root2_mod3k_spine_and_diamond10": {
                "cube_root2_critical_base_and_mod3k_spine_verified": False,
                "cousin_diamond10_outside_cones4to11_descent_verified": True,
                "cousin_diamond10_cone11_8tier_cascade_verified": False,
                "cousin_diamond10_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond10_countermodels_verified": True,
            },
            "front_d_markov_mod1458_and_lower_bound_occupancy": {
                "markov_mod1458_bijection_and_729_lock_verified": False,
                "len10_automatic_weight7_and_mod1458_fiber_verified": True,
                "dyadic_m5_gap_and_constructive_lower_bound_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave13_whole_space_campaign",
            return_value=failed_w13,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond10=False, D=False", buf_fail.getvalue())


class TestWave14WholeSpaceCampaign(unittest.TestCase):
    """End-to-end verification of Wave 14 whole-space red-team, Lean 4 kernel, & CLI gates."""

    def test_wave14_whole_space_campaign_and_witness_bank(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w14_front_a_d2_perron_farkas_and_iterated_dp2,
            audit_w14_front_b_rank4_joint_lcm_9x9_all_u_and_two_pivot_brox,
            audit_w14_front_c_equal_order_popcount_and_diamond11,
            audit_w14_front_d_markov_mod4374_and_quadratic_occupancy,
            load_witness_bank,
            run_wave14_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )
        from collatz_analysis.formal_proofs import generate_full_proof_suite_report

        self.assertEqual(ca.__all__, sorted(ca.__all__))
        for exported_sym in (
            "is_diamond11_cone12",
            "cousin_diamond11_step_int",
            "cousin_diamond11_step_q6",
            "cousin_diamond11_block_return",
            "audit_w14_front_a_d2_perron_farkas_and_iterated_dp2",
            "audit_w14_front_b_rank4_joint_lcm_9x9_all_u_and_two_pivot_brox",
            "audit_w14_front_c_equal_order_popcount_and_diamond11",
            "audit_w14_front_d_markov_mod4374_and_quadratic_occupancy",
            "run_wave14_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")
            self.assertIn(exported_sym, ca.__all__)

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 48)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 22)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 14)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 23)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 111)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 48)
        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W14_H1_WEAK_D2_C39_IDENTITY_COLLAPSE_AND_OMEGA8_DIAMOND11_BARRIER",
            "W14_H2_UNREDUCED_ROW_COL_PRODUCT_AND_SINGLE_PIVOT_BALANCED_BROX",
            "W14_H3_EQUAL_ORDER_EXP_RATIO_AND_POPCOUNT_COUPLED_PREIMAGE_WEIGHTS",
            "W14_H4_UNCONDITIONAL_LEN10_WEIGHT8_WITHOUT_PREFIX_CONDITIONING",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 111)
        self.assertEqual(truth["failed_witness_ids"], ())

        w14 = run_wave14_whole_space_campaign()
        self.assertTrue(w14["passed"])
        self.assertEqual(w14["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w14["universality_gate_passed"])
        self.assertGreaterEqual(w14["witness_bank_total_entries"], 111)
        self.assertGreaterEqual(w14["witness_bank_falsified_count"], 48)

        fa = audit_w14_front_a_d2_perron_farkas_and_iterated_dp2()
        self.assertTrue(fa["m1_4919_c39_c78_and_weak_d2_farkas_verified"])
        self.assertTrue(fa["all_dim_perron_r_nontri_and_trace_syzygy_verified"])
        self.assertTrue(fa["dp2_iterated_carry_no_1_5_cycles_and_steiner_verified"])

        fb = audit_w14_front_b_rank4_joint_lcm_9x9_all_u_and_two_pivot_brox()
        self.assertTrue(fb["rank4_cyclotomic_and_rect_joint_lcm_verified"])
        self.assertTrue(fb["laurent_9x9_t3u3_all_u_cone_and_global_u14_verified"])
        self.assertTrue(fb["two_pivot_brox_telescoping_and_2adic_boost_verified"])

        fc = audit_w14_front_c_equal_order_popcount_and_diamond11()
        self.assertTrue(fc["equal_order_pincer_and_popcount_barriers_verified"])
        self.assertTrue(fc["cousin_diamond11_outside_cones4to12_descent_verified"])
        self.assertTrue(fc["cousin_diamond11_cone12_9tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond11_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond11_countermodels_verified"])

        fd = audit_w14_front_d_markov_mod4374_and_quadratic_occupancy()
        self.assertTrue(fd["markov_mod4374_and_22_plus_5_prefix_dichotomy_verified"])
        self.assertTrue(fd["three_zero_run_quadratic_dyadic_occupancy_verified"])

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave14_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave14_whole_space_campaign"]["passed"])

    def test_wave14_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_balanced_3block_single_pivot_ub_lt_3d,
            _dynamic_pred_c39_weak_d2_forces_int_id_or_leaves_c39,
            _dynamic_pred_eq_exp_32_74_or_popcount_nonincreasing,
            _dynamic_pred_phi2_on_cousin_diamond11_outside_cones4to11,
            _dynamic_pred_rect_6x6_unreduced_row_col_prod_or_9x9_12_19_pos,
            _dynamic_pred_unconditional_len10_weight8_without_prefix,
            cousin_diamond2_phi,
            cousin_diamond10_step_q6,
            cousin_diamond11_block_return,
            cousin_diamond11_step_int,
            cousin_diamond11_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond10_cone11,
            is_diamond11_cone12,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # Boundary & 9-tier cascade checks for T_diamond11 and Cone 12
        self.assertFalse(is_diamond11_cone12(17_178_119_373))
        self.assertFalse(is_diamond11_cone12(51_537_857_740))
        self.assertTrue(is_diamond11_cone12(51_537_857_741))  # 2^34 * 3 - 1749811 (minimal Cone 12)
        self.assertFalse(is_diamond11_cone12((1 << 34) * 15 - 1_749_811))  # coprime23 == 5 != 1
        self.assertEqual(cousin_diamond11_step_int(51_537_857_741), 19_326_696_653)
        self.assertTrue(is_diamond10_cone11(19_326_696_653))
        self.assertGreater(cousin_diamond2_phi(19_326_696_653), cousin_diamond2_phi(51_537_857_741))
        self.assertEqual(cousin_diamond11_block_return(51_537_857_741), (22, 1))
        y_c11 = cousin_diamond11_step_int(206_156_680_397)
        self.assertEqual(y_c11, 77_308_755_149)
        self.assertTrue(is_diamond10_cone11(y_c11))
        self.assertEqual(cousin_diamond11_step_int(77_308_755_149), 28_990_783_181)
        self.assertEqual(cousin_diamond11_step_int(28_990_783_181), 10_871_543_693)
        self.assertEqual(cousin_diamond11_step_int(10_871_543_693), 4_076_828_885)
        self.assertEqual(cousin_diamond11_step_int(4_076_828_885), 95_550_677)
        self.assertEqual(cousin_diamond11_step_int(95_550_677), 2_239_469)
        self.assertEqual(cousin_diamond11_step_int(2_239_469), 839_801)
        self.assertEqual(cousin_diamond11_block_return(206_156_680_397), (21, 1))
        self.assertEqual(cousin_diamond11_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond11_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond11_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond11_step_int(-1), -1)
        self.assertEqual(cousin_diamond11_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond11_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        # Non-integer Q_(6)^+ rationals (including 51537857741/7 and 206156680397/7) ALWAYS bypass Cone 12
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond11_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 51_537_857_741, 206_156_680_397, 51_537_857_741 * den - 1_749_811 * den + 1):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond11_step_q6(f_q6),
                        cousin_diamond10_step_q6(f_q6),
                    )
        for n_int in (1, 2, 3, 27, 51_537_857_741, 206_156_680_397):
            self.assertEqual(
                cousin_diamond11_step_q6(Fraction(n_int, 1)),
                Fraction(cousin_diamond11_step_int(n_int), 1),
            )

        # Error-path validation across Wave 14 primitives
        for bad_x in (True, False, 2.5, "51537857741"):
            with self.assertRaises(ValueError):
                is_diamond11_cone12(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond11_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond11_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond11_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond11_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond11_step_q6(bad_frac)

        # Synthetic witness-bank check on all 6 Wave 14 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_C39_311_TO_263_WEAK_MAT",
                    "seed": 311,  # (6 * 2^8 + 19) // 5 -> 263 in 30 SRS steps inside c39 & c78!
                    "c39_m1_drained_odd": 263,
                    "c39_srs_steps": 30,
                    "c39_weak_d2_strict_mat_rules": 20,
                    "kills_mechanisms": ["c39_weak_d2"],
                },
                {
                    "witness_id": "SYNTH_POPCOUNT_683_TO_1025_AND_EQ_EXP",
                    "seed": 683,  # (2 * 4^5 + 1) // 3 -> 1025 (popcount 6 > 2!)
                    "next_compressed": 1025,
                    "popcount_seed": 6,
                    "popcount_target": 2,
                    "eq_exp_32_74_collapse_k": 2,
                    "kills_mechanisms": ["eq_exp_popcount"],
                },
                {
                    "witness_id": "SYNTH_D11_CONE12_K38_M1",
                    "seed": 3 * (1 << 38) - 1_749_811,  # Cone 12 jumps Phi_2 upward into Cone 11!
                    "cousin_diamond11_next": (9 * (1 << 38) - 3 * 1_749_811 + 1) // 8,
                    "kills_mechanisms": ["phi2_on_diamond11"],
                },
                {
                    "witness_id": "SYNTH_LEN11_WEIGHT7_LOW_PREFIX_ESCAPE",
                    "core_word": [1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1],
                    "q_index": 0,
                    "low_prefix_weight9": 6,
                    "kills_mechanisms": ["len10_w8"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_BALANCED_3BLOCK_19_2_2_30",
                    "balanced_3block_params": [[19, 2], [19, 2], [19, 30]],
                    "kills_mechanisms": ["bal3_brox"],
                }
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_RECT_6X6_ROW_COL_OVERLAP_2_3",
                    "W": 2,
                    "K": 3,
                    "rect_6x6_col_fac": 10368,
                    "kills_mechanisms": ["rect_6x6_overlap"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w14.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthC39Weak", _dynamic_pred_c39_weak_d2_forces_int_id_or_leaves_c39,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_C39_311_TO_263_WEAK_MAT"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthEqPop", _dynamic_pred_eq_exp_32_74_or_popcount_nonincreasing,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_POPCOUNT_683_TO_1025_AND_EQ_EXP"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD11", _dynamic_pred_phi2_on_cousin_diamond11_outside_cones4to11,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D11_CONE12_K38_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthLen10W8", _dynamic_pred_unconditional_len10_weight8_without_prefix,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_LEN11_WEIGHT7_LOW_PREFIX_ESCAPE"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthBal3Brox", _dynamic_pred_balanced_3block_single_pivot_ub_lt_3d,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_BALANCED_3BLOCK_19_2_2_30"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthRectOv", _dynamic_pred_rect_6x6_unreduced_row_col_prod_or_9x9_12_19_pos,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("log2_3_convergents", "SYNTH_RECT_6X6_ROW_COL_OVERLAP_2_3"))

            # Verify primary ground-truth corruption detection across all 8 new Wave 14 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_4919_TO_4151_AND_WEAK_D2_MAT", "c39_weak_d2_strict_mat_rules", 19),
                ("z_pos_high_glide", "ZPOS_POPCOUNT_EXPLOSION_171_TO_257_AND_EQ_EXP", "eq_exp_32_74_collapse_xk", 15),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND11_CONE12_51537857741_JUMP", "cousin_diamond11_steps_to_1", 21),
                ("z_pos_high_glide", "ZPOS_DYADIC_LEN10_WEIGHT7_LOW_PREFIX_ESCAPE", "escape_parity_weight", 8),
                ("m1_q2_pos", "M1_BALANCED_3BLOCK_SINGLE_PIVOT_ESCAPE", "balanced_3block_h0", 18_496_978_463_843_981_213),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND11_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND11_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_RECT_6X6_ROW_COL_OVERLAP_4_7_AND_9X9_12_19_U2_FLIP", "rect_6x6_quot_mod_row", 0),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w14_all8.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 14 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_4919_TO_4151_AND_WEAK_D2_MAT", "c39_srs_steps", 41),
                ("z_pos_high_glide", "ZPOS_POPCOUNT_EXPLOSION_171_TO_257_AND_EQ_EXP", "popcount_seed", 4),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND11_CONE12_51537857741_JUMP", "cousin_diamond11_next", 19_326_696_651),
                ("z_pos_high_glide", "ZPOS_DYADIC_LEN10_WEIGHT7_LOW_PREFIX_ESCAPE", "low_prefix_weight9", 7),
                ("m1_q2_pos", "M1_BALANCED_3BLOCK_SINGLE_PIVOT_ESCAPE", "balanced_3block_h2", 999),
                ("log2_3_convergents", "LAURENT_RECT_6X6_ROW_COL_OVERLAP_4_7_AND_9X9_12_19_U2_FLIP", "laurent_9x9_12_19_u2_det", 1),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w14_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # Verify non-bool garbage and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_C39_4919_TO_4151_AND_WEAK_D2_MAT",
                    {"c39_weak_d2_strict_mat_rules": True},
                    (),
                ),
                (
                    "log2_3_convergents",
                    "LAURENT_RECT_6X6_ROW_COL_OVERLAP_4_7_AND_9X9_12_19_U2_FLIP",
                    {"rect_6x6_lcm_divides": "not_a_bool"},
                    (),
                ),
                (
                    "m1_q2_pos",
                    "M1_BALANCED_3BLOCK_SINGLE_PIVOT_ESCAPE",
                    {},
                    ("balanced_3block_single_pivot_ub",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_LEN10_WEIGHT7_LOW_PREFIX_ESCAPE",
                    {},
                    ("escape_parity_weight",),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w14_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # Verify boundary/malformed-type corruptions (empty core_word, negative q_index, zero denominator,
            # string-coercible ints, non-string x0, negative K) return False cleanly without uncaught exceptions
            boundary_batches = (
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_LEN10_WEIGHT7_LOW_PREFIX_ESCAPE", {"core_word": []}),
                    ("z_pos_high_glide", "ZPOS_POPCOUNT_EXPLOSION_171_TO_257_AND_EQ_EXP", {"next_compressed": "257"}),
                    ("z_pos_high_glide", "ZPOS_C39_4919_TO_4151_AND_WEAK_D2_MAT", {"seed": "4919"}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND11_1_OVER_7", {"denominator": 0}),
                    ("m1_q2_pos", "M1_BALANCED_3BLOCK_SINGLE_PIVOT_ESCAPE", {"x0": 19}),
                    ("log2_3_convergents", "LAURENT_RECT_6X6_ROW_COL_OVERLAP_4_7_AND_9X9_12_19_U2_FLIP", {"K": -1}),
                ],
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_LEN10_WEIGHT7_LOW_PREFIX_ESCAPE", {"q_index": -1}),
                ],
            )
            for idx_bc, batch_bc in enumerate(boundary_batches):
                bad_bc = copy.deepcopy(base_bank)
                for dom, wid, updates in batch_bc:
                    for item in bad_bc["domains"][dom]:
                        if item["witness_id"] == wid:
                            item.update(updates)
                bad_p_bc = Path(tmpdir) / f"corrupt_w14_boundary_{idx_bc}.json"
                bad_p_bc.write_text(json.dumps(bad_bc), encoding="utf-8")
                chk_bc = verify_witness_bank_ground_truth(bad_p_bc)
                self.assertFalse(chk_bc["all_witnesses_ground_truth_verified"])
                for _, wid, updates in batch_bc:
                    self.assertIn(wid, chk_bc["failed_witness_ids"], f"Missing failed ID {wid} on {updates}")

            # Verify dynamic predicate edge cases (odd W = 3, 5 passing unreduced 6x6 product vs even W = 4 failing;
            # 9x9 (12, 19, u=2) sign flip failing vs cone (16, 26, u=2) passing;
            # high-weight length-9 prefix passing w >= 8 vs weight-6 prefix failing)
            for odd_w, k_pair in ((3, 5), (5, 8)):
                self.assertTrue(
                    _dynamic_pred_rect_6x6_unreduced_row_col_prod_or_9x9_12_19_pos(
                        "log2_3_convergents",
                        {"W": odd_w, "K": k_pair, "rect_6x6_col_fac": 10368},
                    )
                )
            self.assertFalse(
                _dynamic_pred_rect_6x6_unreduced_row_col_prod_or_9x9_12_19_pos(
                    "log2_3_convergents",
                    {"W": 4, "K": 7, "rect_6x6_col_fac": 10368},
                )
            )
            self.assertFalse(
                _dynamic_pred_rect_6x6_unreduced_row_col_prod_or_9x9_12_19_pos(
                    "log2_3_convergents",
                    {"W": 12, "K": 19, "laurent_9x9_12_19_u2_det": -25973182180043886600000},
                )
            )
            self.assertTrue(
                _dynamic_pred_rect_6x6_unreduced_row_col_prod_or_9x9_12_19_pos(
                    "log2_3_convergents",
                    {"W": 16, "K": 26, "laurent_9x9_u2_det": 1532798562346060501094400000},
                )
            )
            self.assertTrue(
                _dynamic_pred_unconditional_len10_weight8_without_prefix(
                    "z_pos_high_glide",
                    {"core_word": [1] * 10, "q_index": 0, "low_prefix_weight9": 9},
                )
            )

    def test_wave14_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 67)
        self.assertGreaterEqual(res["theorems_audited"], 2423)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 620)
        self.assertTrue(any(Path(p).name == "Wave14WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave14WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w14_theorems = (
            "m1_4919_to_4151_c39_c78_and_weak_d2_farkas_cert",
            "m1_4919_to_4151_reach_and_weak_d2_farkas_lock",
            "twosided_c39_c78_all_dim_perron_and_r_nontri_impossibility",
            "twosided_c39_c78_all_dim_four_rule_trace_syzygy",
            "leftAnchoredDP2_iterated_affine_carry_and_cycle_laws",
            "laurent_rank4_third_order_cyclotomic_confluent_divisibility",
            "laurent_rect_6x6_joint_row_col_lcm_and_reduced_bound",
            "laurent_9x9_t3u3_all_u_cone_positivity_and_multiu_nonvanishing",
            "m_block_two_pivot_telescoping_and_2adic_quotient_boost",
            "eventual_equal_order_exp_ratio_all_bases_impossibility",
            "eventual_joint_bitlength_popcount_exp_impossibility",
            "cousinDiamond11StepInt_ofNat_eq",
            "cousin_diamond11_outside_cones4to12_strict_descent",
            "not_cone12_of_mod3_ne_2",
            "not_cone12_six_mul_pow9_sub1",
            "cousin_diamond11_cones4to12_exact_return",
            "cousin_diamond11_global_convergence",
            "cousin_diamond11_r_block_spiral_climb_and_laurent_impossibility",
            "cousin_diamond11_q6_noninteger_avoids_cone12",
            "invMod17179869184Odd_mul_and_q6_nat_agreement",
            "cousin_diamond11_counter_model_separation",
            "markovShift_mod4374_bijection_and_prefix22_weight8_dichotomy",
            "dyadic_window_three_zero_run_quadratic_occupancy",
            "cousin_diamond11_even9_spine_drain",
        )
        for thm in w14_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        for axfree_thm in (
            "not_cone12_of_mod3_ne_2",
            "cousin_diamond11_counter_model_separation",
        ):
            self.assertEqual(ax_map[axfree_thm], [], f"Expected [] axioms on {axfree_thm}")

        for choice_free_thm in (
            "m1_4919_to_4151_c39_c78_and_weak_d2_farkas_cert",
            "twosided_c39_c78_all_dim_four_rule_trace_syzygy",
            "leftAnchoredDP2_iterated_affine_carry_and_cycle_laws",
            "m_block_two_pivot_telescoping_and_2adic_quotient_boost",
            "eventual_joint_bitlength_popcount_exp_impossibility",
            "not_cone12_six_mul_pow9_sub1",
            "cousin_diamond11_q6_noninteger_avoids_cone12",
            "cousin_diamond11_even9_spine_drain",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[choice_free_thm],
                f"Expected choice-free proof on {choice_free_thm}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 14 Lean modules
        for w14_mod in ("Wave14WholeSpaceCore.lean", "Wave14WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w14_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w14_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w14_mod}: {import_lines}",
            )

        w14_src = (
            (pkg_dir / "CollatzFormal/Wave14WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave14WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w14_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w14_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w14_src)
        self.assertEqual(len(doc_matches), 22)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave14WholeSpaceCore.lean",
            "CollatzFormal/Wave14WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w14_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave14_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 14 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond11=True, D=True", out)
        self.assertLess(
            out.index("[Wave 13 Whole-Space Proof Loop]"),
            out.index("[Wave 14 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 14 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w14 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 111,
            "witness_bank_falsified_count": 48,
            "witness_bank_ground_truth_verified": True,
            "front_a_d2_perron_farkas_and_iterated_dp2": {
                "m1_4919_c39_c78_and_weak_d2_farkas_verified": True,
                "all_dim_perron_r_nontri_and_trace_syzygy_verified": False,
                "dp2_iterated_carry_no_1_5_cycles_and_steiner_verified": True,
            },
            "front_b_rank4_joint_lcm_9x9_all_u_and_two_pivot_brox": {
                "rank4_cyclotomic_and_rect_joint_lcm_verified": True,
                "laurent_9x9_t3u3_all_u_cone_and_global_u14_verified": False,
                "two_pivot_brox_telescoping_and_2adic_boost_verified": True,
            },
            "front_c_equal_order_popcount_and_diamond11": {
                "equal_order_pincer_and_popcount_barriers_verified": False,
                "cousin_diamond11_outside_cones4to12_descent_verified": True,
                "cousin_diamond11_cone12_9tier_cascade_verified": False,
                "cousin_diamond11_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond11_countermodels_verified": True,
            },
            "front_d_markov_mod4374_and_quadratic_occupancy": {
                "markov_mod4374_and_22_plus_5_prefix_dichotomy_verified": False,
                "three_zero_run_quadratic_dyadic_occupancy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave14_whole_space_campaign",
            return_value=failed_w14,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond11=False, D=False", buf_fail.getvalue())


class TestWave15WholeSpaceCampaign(unittest.TestCase):
    """End-to-end verification of Wave 15 whole-space red-team, Lean 4 kernel, & CLI gates."""

    def test_wave15_whole_space_campaign_and_witness_bank(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w15_front_a_nonuniform_d2_and_dp2_10cycle_twoblock,
            audit_w15_front_b_arbitrary_u_confluence_9x9_conefree_and_three_pivot_brox,
            audit_w15_front_c_popcount_penalizing_alt_trans_and_diamond12,
            audit_w15_front_d_markov_mod13122_and_arbitrary_degree_occupancy,
            load_witness_bank,
            run_wave15_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )
        from collatz_analysis.formal_proofs import generate_full_proof_suite_report

        self.assertEqual(ca.__all__, sorted(ca.__all__))
        for exported_sym in (
            "is_diamond12_cone13",
            "cousin_diamond12_step_int",
            "cousin_diamond12_step_q6",
            "cousin_diamond12_block_return",
            "audit_w15_front_a_nonuniform_d2_and_dp2_10cycle_twoblock",
            "audit_w15_front_b_arbitrary_u_confluence_9x9_conefree_and_three_pivot_brox",
            "audit_w15_front_c_popcount_penalizing_alt_trans_and_diamond12",
            "audit_w15_front_d_markov_mod13122_and_arbitrary_degree_occupancy",
            "run_wave15_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")
            self.assertIn(exported_sym, ca.__all__)

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 52)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 25)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 15)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 24)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 120)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 52)
        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W15_H1_NONUNIFORM_MIXED_ZERODIAG_D2_STRATA_AND_OMEGA9_DIAMOND12_BARRIER",
            "W15_H2_CONELESS_9X9_SIGN_EXTRAPOLATION_AND_TWO_PIVOT_4BLOCK_BROX",
            "W15_H3_POPCOUNT_PENALIZING_AND_ALT_TRANSITION_COUPLED_PREIMAGE_WEIGHTS",
            "W15_H4_PREFIX22_LEN11_WEIGHT9_WITHOUT_WEIGHT8_PREFIX_FILTER",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 120)
        self.assertEqual(truth["failed_witness_ids"], ())

        w15 = run_wave15_whole_space_campaign()
        self.assertTrue(w15["passed"])
        self.assertEqual(w15["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w15["universality_gate_passed"])
        self.assertGreaterEqual(w15["witness_bank_total_entries"], 120)
        self.assertGreaterEqual(w15["witness_bank_falsified_count"], 52)

        fa = audit_w15_front_a_nonuniform_d2_and_dp2_10cycle_twoblock()
        self.assertTrue(fa["c39_c78_interior_topleft_lock_and_bt_collapse_verified"])
        self.assertTrue(fa["param_mixed_zerodiag_t_coupled_farkas_verified"])
        self.assertTrue(fa["dp2_no_1_10_cycles_and_twoblock_locks_verified"])

        fb = audit_w15_front_b_arbitrary_u_confluence_9x9_conefree_and_three_pivot_brox()
        self.assertTrue(fb["arbitrary_u_all_blocks_confluence_and_majorant_verified"])
        self.assertTrue(fb["laurent_9x9_t3u3_conefree_and_u18_verified"])
        self.assertTrue(fb["three_pivot_brox_and_mod_pow2_2adic_boost_verified"])

        fc = audit_w15_front_c_popcount_penalizing_alt_trans_and_diamond12()
        self.assertTrue(fc["popcount_penalizing_and_alt_transition_barriers_verified"])
        self.assertTrue(fc["cousin_diamond12_outside_cones4to13_descent_verified"])
        self.assertTrue(fc["cousin_diamond12_cone13_10tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond12_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond12_countermodels_verified"])

        fd = audit_w15_front_d_markov_mod13122_and_arbitrary_degree_occupancy()
        self.assertTrue(fd["markov_mod13122_and_prefix8_weight9_dichotomy_verified"])
        self.assertTrue(fd["arbitrary_degree_polynomial_dyadic_occupancy_verified"])

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave15_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave15_whole_space_campaign"]["passed"])

    def test_wave15_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_balanced_4block_two_pivot_ub_lt_3d,
            _dynamic_pred_c39_topleft_unit_on_boundaries_or_bt_zero_strict_mat,
            _dynamic_pred_laurent_9x9_pos_on_3k_le_5w_without_3w_lt_2k,
            _dynamic_pred_m1_no_one_block_6_to_10_odd_step_cycles,
            _dynamic_pred_phi2_on_cousin_diamond12_outside_cones4to12,
            _dynamic_pred_popcount_nondecreasing_or_alt_trans_monotone,
            _dynamic_pred_prefix22_forces_len11_weight9,
            cousin_diamond2_phi,
            cousin_diamond11_step_q6,
            cousin_diamond12_block_return,
            cousin_diamond12_step_int,
            cousin_diamond12_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond11_cone12,
            is_diamond12_cone13,
            laurent_twobase_9x9_t3u3_det_matrix,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # Boundary & 10-tier /32 cascade checks for T_diamond12 and Cone 13
        self.assertFalse(is_diamond12_cone13(549_737_149_237))
        self.assertFalse(is_diamond12_cone13(1_649_248_777_012))
        self.assertTrue(is_diamond12_cone13(1_649_248_777_013))  # 2^39 * 3 - 18664651 (minimal Cone 13)
        self.assertFalse(is_diamond12_cone13((1 << 39) * 15 - 18_664_651))  # coprime23 == 5 != 1
        self.assertFalse(is_diamond12_cone13((1 << 39) * 5 - 18_664_651))  # x % 3 == 0 != 2
        self.assertEqual(cousin_diamond12_step_int(1_649_248_777_013), 154_617_072_845)
        self.assertTrue(is_diamond11_cone12(154_617_072_845))
        self.assertEqual(cousin_diamond12_block_return(1_649_248_777_013), (24, 1))
        y_c12 = cousin_diamond12_step_int(9_895_585_985_333)
        self.assertEqual(y_c12, 927_711_186_125)
        self.assertTrue(is_diamond11_cone12(y_c12))
        self.assertGreater(cousin_diamond2_phi(y_c12), cousin_diamond2_phi(9_895_585_985_333))
        self.assertEqual(cousin_diamond12_step_int(927_711_186_125), 347_891_694_797)
        self.assertEqual(cousin_diamond12_step_int(347_891_694_797), 130_459_385_549)
        self.assertEqual(cousin_diamond12_step_int(130_459_385_549), 48_922_269_581)
        self.assertEqual(cousin_diamond12_step_int(48_922_269_581), 18_345_851_093)
        self.assertEqual(cousin_diamond12_step_int(18_345_851_093), 429_980_885)
        self.assertEqual(cousin_diamond12_step_int(429_980_885), 10_077_677)
        self.assertEqual(cousin_diamond12_step_int(10_077_677), 3_779_129)
        self.assertEqual(cousin_diamond12_block_return(9_895_585_985_333), (22, 1))
        self.assertEqual(cousin_diamond12_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond12_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond12_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond12_step_int(-1), -1)
        self.assertEqual(cousin_diamond12_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond12_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        # Non-integer Q_(6)^+ rationals ALWAYS bypass Cone 13
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond12_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 1_649_248_777_013, 9_895_585_985_333, 1_649_248_777_013 * den + 2):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond12_step_q6(f_q6),
                        cousin_diamond11_step_q6(f_q6),
                    )
        for n_int in (1, 2, 3, 27, 1_649_248_777_013, 9_895_585_985_333):
            self.assertEqual(
                cousin_diamond12_step_q6(Fraction(n_int, 1)),
                Fraction(cousin_diamond12_step_int(n_int), 1),
            )

        # Error-path validation across Wave 15 primitives (including strict bool rejection)
        for bad_x in (True, False, 2.5, "9895585985333"):
            with self.assertRaises(ValueError):
                is_diamond12_cone13(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond12_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond12_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond12_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond12_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond12_step_q6(bad_frac)

        # Synthetic witness-bank check on all 6 Wave 15 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_C39_BND_VAL5_AND_BT24",
                    "seed": 31,
                    "c39_boundary_pair": [6, 9],
                    "c39_boundary_topleft_val": 5,
                    "c39_active_interior_count": 21,
                    "c39_bt_nontri_strict_rules": 24,
                    "kills_mechanisms": ["c39_bt"],
                },
                {
                    "witness_id": "SYNTH_POPCOUNT_DROP_585_TO_878",
                    "seed": 585,  # (8^4 - 1) // 7 -> 878 (bit_length 10 == 10, popcount 4 < 7!)
                    "next_compressed": 878,
                    "pop_drop_seed_popcount": 4,
                    "pop_drop_target_popcount": 7,
                    "kills_mechanisms": ["pop_pen"],
                },
                {
                    "witness_id": "SYNTH_D12_CONE13_K46_M2",
                    "seed": 9 * (1 << 46) - 18_664_651,
                    "cousin_diamond12_next": (27 * (1 << 46) - 3 * 18_664_651 + 1) // 32,
                    "kills_mechanisms": ["phi2_on_diamond12"],
                },
                {
                    "witness_id": "SYNTH_MED_PREFIX_LEN11_W8",
                    "core_word": [1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1],
                    "q_index": 0,
                    "med_prefix_weight9": 7,
                    "kills_mechanisms": ["pref22_w9"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_BALANCED_4BLOCK_34_2_2_2_74",
                    "balanced_4block_params": [[34, 2], [34, 2], [34, 2], [34, 74]],
                    "kills_mechanisms": ["bal4_brox"],
                }
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_LAURENT_9X9_14_22_U4_FLIP",
                    "W": 14,
                    "K": 22,
                    "laurent_9x9_7_11_u4_det": laurent_twobase_9x9_t3u3_det_matrix(14, 22, 4),
                    "kills_mechanisms": ["laurent_9x9_14_22"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w15.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthC39BT", _dynamic_pred_c39_topleft_unit_on_boundaries_or_bt_zero_strict_mat,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_C39_BND_VAL5_AND_BT24"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "SynthPopDrop", _dynamic_pred_popcount_nondecreasing_or_alt_trans_monotone,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_POPCOUNT_DROP_585_TO_878"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD12", _dynamic_pred_phi2_on_cousin_diamond12_outside_cones4to12,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D12_CONE13_K46_M2"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthPref22W9", _dynamic_pred_prefix22_forces_len11_weight9,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_MED_PREFIX_LEN11_W8"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthBal4Brox", _dynamic_pred_balanced_4block_two_pivot_ub_lt_3d,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_BALANCED_4BLOCK_34_2_2_2_74"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "Synth9x9Flip", _dynamic_pred_laurent_9x9_pos_on_3k_le_5w_without_3w_lt_2k,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_9X9_14_22_U4_FLIP"))

            # Verify primary ground-truth corruption detection across all 9 new Wave 15 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_BOUNDARY_TOPLEFT_GROWTH_VS_INTERIOR_UNIT_LOCK", "c39_bt_nontri_strict_rules", 23),
                ("z_pos_high_glide", "ZPOS_POPCOUNT_DROP_4681_TO_7022_AND_ALT_TRANSITIONS", "pop_drop_seed_popcount", 6),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND12_CONE13_9895585985333_JUMP", "cousin_diamond12_steps_to_1", 21),
                ("z_pos_high_glide", "ZPOS_DYADIC_LEN16_WEIGHT8_MED_PREFIX_ESCAPE", "med_escape_parity_weight", 9),
                ("m1_q2_pos", "M1_DP2_8CYCLE_6305_OVER_1631", "weight_w", 7),
                ("m1_q2_pos", "M1_BALANCED_4BLOCK_TWO_PIVOT_ESCAPE", "balanced_4block_h0", 999),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND12_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND12_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_9X9_7_11_U4_DOUBLE_SIGN_FLIP", "laurent_9x9_7_11_u4_det", 1),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w15_all9.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 15 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_BOUNDARY_TOPLEFT_GROWTH_VS_INTERIOR_UNIT_LOCK", "c39_active_interior_count", 20),
                ("z_pos_high_glide", "ZPOS_POPCOUNT_DROP_4681_TO_7022_AND_ALT_TRANSITIONS", "alt_trans_171", 5),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND12_CONE13_9895585985333_JUMP", "cousin_diamond12_next", 927_711_186_123),
                ("z_pos_high_glide", "ZPOS_DYADIC_LEN16_WEIGHT8_MED_PREFIX_ESCAPE", "med_prefix_weight9", 8),
                ("m1_q2_pos", "M1_BALANCED_4BLOCK_TWO_PIVOT_ESCAPE", "balanced_4block_three_pivot_ub", 123),
                ("log2_3_convergents", "LAURENT_9X9_7_11_U4_DOUBLE_SIGN_FLIP", "laurent_9x9_7_11_u5_det", -1),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w15_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # Verify bool-masquerading-as-int and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_C39_BOUNDARY_TOPLEFT_GROWTH_VS_INTERIOR_UNIT_LOCK",
                    {"c39_boundary_topleft_val": True},
                    (),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_POPCOUNT_DROP_4681_TO_7022_AND_ALT_TRANSITIONS",
                    {"alt_trans_31": False},
                    (),
                ),
                (
                    "m1_q2_pos",
                    "M1_BALANCED_4BLOCK_TWO_PIVOT_ESCAPE",
                    {},
                    ("balanced_4block_three_pivot_ub",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_LEN16_WEIGHT8_MED_PREFIX_ESCAPE",
                    {},
                    ("med_escape_parity_weight",),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w15_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # Verify boundary/malformed-type corruptions return False cleanly without uncaught exceptions
            boundary_batches = (
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_LEN16_WEIGHT8_MED_PREFIX_ESCAPE", {"core_word": []}),
                    ("z_pos_high_glide", "ZPOS_POPCOUNT_DROP_4681_TO_7022_AND_ALT_TRANSITIONS", {"seed": "4681"}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND12_1_OVER_7", {"denominator": 0}),
                    ("m1_q2_pos", "M1_BALANCED_4BLOCK_TWO_PIVOT_ESCAPE", {"x0": 17}),
                    ("log2_3_convergents", "LAURENT_9X9_7_11_U4_DOUBLE_SIGN_FLIP", {"K": -1}),
                ],
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_LEN16_WEIGHT8_MED_PREFIX_ESCAPE", {"q_index": -1}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND12_1_OVER_7", {"x0": "1/3", "numerator": 1, "denominator": 3}),
                    ("m1_q2_pos", "M1_251_OVER_13_POTENTIAL", {"x1": "1/0"}),
                    ("m1_q2_pos", "M1_17_OVER_35_SHARED_FACTOR_GCD5", {"spiral_params": ["bad"]}),
                    ("m2_z_neg", "M2_NEG1_UNIT_CYCLE", {"period_k": True}),
                    ("m3_supercritical", "M3_COUSIN_DIAMOND12_7X1_CYCLE5", {"multiplier_q": 2}),
                ],
                [
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND12_1_OVER_7", {"orbit": ["bad_frac"]}),
                    ("m2_z_neg", "M2_NEG1_UNIT_CYCLE", {"period_k": -1}),
                ],
                [
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND12_1_OVER_7", {"orbit": ["1/0"]}),
                    ("m2_z_neg", "M2_NEG1_UNIT_CYCLE", {"orbit": ["bad"]}),
                ],
            )
            for idx_bc, batch_bc in enumerate(boundary_batches):
                bad_bc = copy.deepcopy(base_bank)
                for dom, wid, updates in batch_bc:
                    for item in bad_bc["domains"][dom]:
                        if item["witness_id"] == wid:
                            item.update(updates)
                bad_p_bc = Path(tmpdir) / f"corrupt_w15_boundary_{idx_bc}.json"
                bad_p_bc.write_text(json.dumps(bad_bc), encoding="utf-8")
                chk_bc = verify_witness_bank_ground_truth(bad_p_bc)
                self.assertFalse(chk_bc["all_witnesses_ground_truth_verified"])
                for _, wid, updates in batch_bc:
                    self.assertIn(wid, chk_bc["failed_witness_ids"], f"Missing failed ID {wid} on {updates}")

            # Verify dynamic predicate edge cases (inside-cone (5, 8) passing vs (7, 11) failing;
            # weight-8 prefix [1]*9 + [0, 1] passing w >= 9 vs weight-7 prefix failing;
            # alt_trans-only witness refuting monotonicity; synthetic 6-step M1 DP2 cycle refuting 6..10-cycle freedom)
            self.assertTrue(
                _dynamic_pred_laurent_9x9_pos_on_3k_le_5w_without_3w_lt_2k(
                    "log2_3_convergents",
                    {"W": 5, "K": 8, "laurent_9x9_7_11_u4_det": laurent_twobase_9x9_t3u3_det_matrix(5, 8, 4)},
                )
            )
            self.assertFalse(
                _dynamic_pred_laurent_9x9_pos_on_3k_le_5w_without_3w_lt_2k(
                    "log2_3_convergents",
                    {"W": 7, "K": 11, "laurent_9x9_7_11_u4_det": -71055063627258891686260327745261832000000000},
                )
            )
            self.assertTrue(
                _dynamic_pred_prefix22_forces_len11_weight9(
                    "z_pos_high_glide",
                    {"core_word": [1] * 9 + [0, 1], "q_index": 0, "med_prefix_weight9": 9},
                )
            )
            self.assertFalse(
                _dynamic_pred_popcount_nondecreasing_or_alt_trans_monotone(
                    "z_pos_high_glide",
                    {"alt_trans_257": 2, "alt_trans_171": 6},
                )
            )
            self.assertFalse(
                _dynamic_pred_m1_no_one_block_6_to_10_odd_step_cycles(
                    "m1_q2_pos",
                    {
                        "numerator": 3**6 - 2**6,  # 665 / (1024 - 729) = 665 / 295 = 133 / 59
                        "denominator": 1024 - 729,
                        "period_k": 10,
                        "weight_w": 6,
                        "m_blocks": 1,
                        "parity_vector": [1] * 6 + [0] * 4,
                    },
                )
            )

    def test_wave15_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 69)
        self.assertGreaterEqual(res["theorems_audited"], 2441)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 621)
        self.assertTrue(any(Path(p).name == "Wave15WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave15WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w15_theorems = (
            "c39_c78_interior_topleft_unit_lock_and_boundary_growth",
            "twosided_c39_c78_nonuniform_mixed_zerodiag_bt_impossibility",
            "param_mixed_zerodiag_t_coupled_d2_farkas_lock",
            "leftAnchoredDP2_no_1_to_10_cycles_and_two_block_locks",
            "laurent_all_blocks_arbitrary_U_confluent_divisibility_and_majorant",
            "laurent_9x9_t3u3_conefree_nonvanishing_and_multiu_ceiling",
            "m_block_three_pivot_and_mod_pow2_2adic_quotient_boost",
            "eventual_popcount_penalizing_all_bases_joint_exp_impossibility",
            "eventual_joint_bitlength_alt_transitions_exp_impossibility",
            "cousin_diamond12_q6_noninteger_avoids_cone13",
            "cousin_diamond12_hensel_inv_and_nat_int_q6_agreement",
            "cousin_diamond12_outside_cones4to13_descent_and_mod63_nonreentry",
            "cousin_diamond12_cones4to13_exact_return",
            "cousin_diamond12_global_convergence",
            "cousin_diamond12_ten_tier_cascade_and_laurent_impossibility",
            "cousin_diamond12_counter_model_separation",
            "markovShift_mod13122_bijection_and_prefix8_weight9_dichotomy",
            "dyadic_window_arbitrary_degree_polynomial_occupancy",
        )
        for thm in w15_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(
            ax_map["cousin_diamond12_counter_model_separation"],
            [],
            "Expected [] axioms on cousin_diamond12_counter_model_separation",
        )
        self.assertNotIn(
            "Classical.choice",
            ax_map["cousin_diamond12_q6_noninteger_avoids_cone13"],
            "Expected choice-free Q_(6)^+ avoidance on cousin_diamond12_q6_noninteger_avoids_cone13",
        )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 15 Lean modules
        for w15_mod in ("Wave15WholeSpaceCore.lean", "Wave15WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w15_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w15_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w15_mod}: {import_lines}",
            )

        w15_src = (
            (pkg_dir / "CollatzFormal/Wave15WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave15WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w15_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w15_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w15_src)
        self.assertEqual(len(doc_matches), 18)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave15WholeSpaceCore.lean",
            "CollatzFormal/Wave15WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w15_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave15_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 15 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond12=True, D=True", out)
        self.assertLess(
            out.index("[Wave 14 Whole-Space Proof Loop]"),
            out.index("[Wave 15 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 15 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w15 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 120,
            "witness_bank_falsified_count": 52,
            "witness_bank_ground_truth_verified": True,
            "front_a_nonuniform_d2_and_dp2_10cycle_twoblock": {
                "c39_c78_interior_topleft_lock_and_bt_collapse_verified": True,
                "param_mixed_zerodiag_t_coupled_farkas_verified": False,
                "dp2_no_1_10_cycles_and_twoblock_locks_verified": True,
            },
            "front_b_arbitrary_u_confluence_9x9_conefree_and_three_pivot_brox": {
                "arbitrary_u_all_blocks_confluence_and_majorant_verified": True,
                "laurent_9x9_t3u3_conefree_and_u18_verified": False,
                "three_pivot_brox_and_mod_pow2_2adic_boost_verified": True,
            },
            "front_c_popcount_penalizing_alt_trans_and_diamond12": {
                "popcount_penalizing_and_alt_transition_barriers_verified": False,
                "cousin_diamond12_outside_cones4to13_descent_verified": True,
                "cousin_diamond12_cone13_10tier_cascade_verified": False,
                "cousin_diamond12_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond12_countermodels_verified": True,
            },
            "front_d_markov_mod13122_and_arbitrary_degree_occupancy": {
                "markov_mod13122_and_prefix8_weight9_dichotomy_verified": False,
                "arbitrary_degree_polynomial_dyadic_occupancy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave15_whole_space_campaign",
            return_value=failed_w15,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond12=False, D=False", buf_fail.getvalue())


class TestWave16WholeSpaceCampaign(unittest.TestCase):
    """End-to-end verification of Wave 16 whole-space red-team, Lean 4 kernel, & CLI gates."""

    def test_wave16_whole_space_campaign_and_witness_bank(self) -> None:
        import collatz_analysis as ca
        from collatz_analysis.cs_cegar_redteam import (
            audit_w16_front_a_coupled_r_bnd_t_toprow_and_dp2_15cycle_threeblock,
            audit_w16_front_b_rect_lcm_all_u_gt_t_9x9_rays_and_p_pivot_brox,
            audit_w16_front_c_three_var_lpt_exp_and_diamond13,
            audit_w16_front_d_markov_mod39366_and_compressed_exponential_occupancy,
            load_witness_bank,
            run_wave16_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )
        from collatz_analysis.formal_proofs import generate_full_proof_suite_report

        self.assertEqual(ca.__all__, sorted(ca.__all__))
        for exported_sym in (
            "choose_ternary_carry_step",
            "is_diamond13_cone14",
            "cousin_diamond13_step_int",
            "cousin_diamond13_step_q6",
            "cousin_diamond13_block_return",
            "audit_w16_front_a_coupled_r_bnd_t_toprow_and_dp2_15cycle_threeblock",
            "audit_w16_front_b_rect_lcm_all_u_gt_t_9x9_rays_and_p_pivot_brox",
            "audit_w16_front_c_three_var_lpt_exp_and_diamond13",
            "audit_w16_front_d_markov_mod39366_and_compressed_exponential_occupancy",
            "run_wave16_whole_space_campaign",
        ):
            self.assertTrue(hasattr(ca, exported_sym), f"Missing package export: {exported_sym}")
            self.assertIn(exported_sym, ca.__all__)

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 56)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 28)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 16)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 25)
        self.assertGreaterEqual(sum(len(v) for v in bank["domains"].values()), 129)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 56)
        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W16_H1_COUPLED_R_BOUNDARY_T_TOPROW_D2_AND_OMEGA10_DIAMOND13_BARRIER",
            "W16_H2_UNREDUCED_GENERAL_RECT_PRODUCT_AND_THREE_PIVOT_5BLOCK_BROX",
            "W16_H3_COUPLED_3VAR_BITLENGTH_POPCOUNT_ALT_EXP_PREIMAGE_WEIGHTS",
            "W16_H4_PREFIX8_WEIGHT10_WITHOUT_ALL_ONES_FILTER_AND_SUBEXPONENTIAL_OCCUPANCY_BARRIER",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 129)
        self.assertEqual(truth["failed_witness_ids"], ())

        w16 = run_wave16_whole_space_campaign()
        self.assertTrue(w16["passed"])
        self.assertEqual(w16["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w16["universality_gate_passed"])
        self.assertGreaterEqual(w16["witness_bank_total_entries"], 129)
        self.assertGreaterEqual(w16["witness_bank_falsified_count"], 56)

        fa = audit_w16_front_a_coupled_r_bnd_t_toprow_and_dp2_15cycle_threeblock()
        self.assertTrue(fa["c39_c78_tr_cascade_collapse_verified"])
        self.assertTrue(fa["coupled_r_bnd_and_t_toprow_cones_farkas_verified"])
        self.assertTrue(fa["dp2_no_1_15_cycles_and_threeblock_locks_verified"])

        fb = audit_w16_front_b_rect_lcm_all_u_gt_t_9x9_rays_and_p_pivot_brox()
        self.assertTrue(fb["rect_all_u_gt_t_row_vandermonde_and_joint_lcm_verified"])
        self.assertTrue(fb["laurent_9x9_t3u3_higher_resonant_rays_verified"])
        self.assertTrue(fb["recursive_p_pivot_brox_squeeze_verified"])

        fc = audit_w16_front_c_three_var_lpt_exp_and_diamond13()
        self.assertTrue(fc["three_var_lpt_all_octant_barriers_verified"])
        self.assertTrue(fc["cousin_diamond13_outside_cones4to14_descent_verified"])
        self.assertTrue(fc["cousin_diamond13_cone14_11tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond13_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond13_countermodels_verified"])

        fd = audit_w16_front_d_markov_mod39366_and_compressed_exponential_occupancy()
        self.assertTrue(fd["markov_mod39366_and_prefix1_weight10_quadripartition_verified"])
        self.assertTrue(fd["compressed_exponential_dyadic_occupancy_verified"])

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave16_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave16_whole_space_campaign"]["passed"])

    def test_wave16_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import math
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _bareiss_det_exact,
            _dynamic_pred_balanced_5block_three_pivot_ub_lt_3d,
            _dynamic_pred_c39_w15_farkas_covers_coupled_t_toprow_or_pure_t_nonzero,
            _dynamic_pred_laurent_rect_8x8_t2u4_unreduced_product_divides,
            _dynamic_pred_m1_no_one_block_11_to_15_odd_step_cycles,
            _dynamic_pred_phi2_on_cousin_diamond13_outside_cones4to13,
            _dynamic_pred_prefix8_forces_len11_weight10,
            _dynamic_pred_three_var_resonant_bp4_bt_half_preimage_weight,
            choose_ternary_carry_step,
            cousin_diamond2_phi,
            cousin_diamond12_step_q6,
            cousin_diamond13_block_return,
            cousin_diamond13_step_int,
            cousin_diamond13_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond12_cone13,
            is_diamond13_cone14,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        def _rect_8x8_t2u4_m0_det(w_v: int, k_v: int) -> int:
            rows8 = [(i_r % 4, i_r // 4) for i_r in range(8)]
            cols8 = [(j_c % 2, j_c // 2) for j_c in range(8)]
            return _bareiss_det_exact(
                [
                    [
                        math.comb(r_i * w_v + s_i * k_v, t_i) * (1 << ((r_i * w_v + s_i * k_v) * m_i))
                        for (t_i, m_i) in cols8
                    ]
                    for (r_i, s_i) in rows8
                ]
            )

        # Exhaustive spec & error-path checks on choose_ternary_carry_step
        for r9 in (1, 2, 4, 5, 7, 8):
            for e6 in range(6):
                s0 = choose_ternary_carry_step(r9, e6, 0)
                s1 = choose_ternary_carry_step(r9, e6, 1)
                self.assertIn(s0, range(3, 9))
                self.assertIn(s1, range(3, 9))
                self.assertNotEqual(s0, s1)
                self.assertEqual((r9 - pow(2, (e6 - s0) % 6, 9)) % 9, 3)
                self.assertEqual((r9 - pow(2, (e6 - s1) % 6, 9)) % 9, 6)
        for bad_r9 in (-1, 0, 3, 6, 9, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_ternary_carry_step(bad_r9, 0, 0)  # type: ignore[arg-type]
        for bad_e6 in (-1, 6, True, False, 1.5):
            with self.assertRaises(ValueError):
                choose_ternary_carry_step(1, bad_e6, 0)  # type: ignore[arg-type]
        for bad_bit in (-1, 2, True, False, "0"):
            with self.assertRaises(ValueError):
                choose_ternary_carry_step(1, 0, bad_bit)  # type: ignore[arg-type]

        # Boundary & 11-tier /128 cascade checks for T_diamond13 and Cone 14
        self.assertFalse(is_diamond13_cone14(70_367_947_819_221))
        self.assertFalse(is_diamond13_cone14(211_105_436_174_548))
        self.assertTrue(is_diamond13_cone14(211_105_436_174_549))  # 2^46 * 3 - 796358443 (minimal Cone 14)
        self.assertFalse(is_diamond13_cone14((1 << 46) * 15 - 796_358_443))  # coprime23 == 5 != 1
        self.assertFalse(is_diamond13_cone14((1 << 46) * 5 - 796_358_443))  # x % 3 == 0 != 2
        self.assertEqual(cousin_diamond13_step_int(211_105_436_174_549), 4_947_783_660_341)
        self.assertTrue(is_diamond12_cone13(4_947_783_660_341))
        self.assertEqual(cousin_diamond13_block_return(211_105_436_174_549), (26, 1))
        y_c13 = cousin_diamond13_step_int(844_424_133_773_525)
        self.assertEqual(y_c13, 19_791_190_635_317)
        self.assertTrue(is_diamond12_cone13(y_c13))
        self.assertGreater(cousin_diamond2_phi(y_c13), cousin_diamond2_phi(844_424_133_773_525))
        self.assertEqual(cousin_diamond13_step_int(19_791_190_635_317), 1_855_424_122_061)
        self.assertEqual(cousin_diamond13_step_int(1_855_424_122_061), 695_784_045_773)
        self.assertEqual(cousin_diamond13_step_int(695_784_045_773), 260_919_017_165)
        self.assertEqual(cousin_diamond13_step_int(260_919_017_165), 97_844_631_437)
        self.assertEqual(cousin_diamond13_step_int(97_844_631_437), 36_691_736_789)
        self.assertEqual(cousin_diamond13_step_int(36_691_736_789), 859_962_581)
        self.assertEqual(cousin_diamond13_step_int(859_962_581), 20_155_373)
        self.assertEqual(cousin_diamond13_step_int(20_155_373), 7_558_265)
        self.assertEqual(cousin_diamond13_block_return(844_424_133_773_525), (24, 1))
        self.assertEqual(cousin_diamond13_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond13_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond13_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond13_step_int(-1), -1)
        self.assertEqual(cousin_diamond13_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond13_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        # Non-integer Q_(6)^+ rationals ALWAYS bypass Cone 14
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond13_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 211_105_436_174_549, 844_424_133_773_525, 211_105_436_174_549 * den + 2):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond13_step_q6(f_q6),
                        cousin_diamond12_step_q6(f_q6),
                    )
        for n_int in (1, 2, 3, 27, 211_105_436_174_549, 844_424_133_773_525):
            self.assertEqual(
                cousin_diamond13_step_q6(Fraction(n_int, 1)),
                Fraction(cousin_diamond13_step_int(n_int), 1),
            )

        # Error-path validation across Wave 16 T_diamond13 primitives (including strict bool rejection)
        for bad_x in (True, False, 2.5, "844424133773525"):
            with self.assertRaises(ValueError):
                is_diamond13_cone14(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond13_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond13_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond13_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond13_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond13_step_q6(bad_frac)

        # Synthetic witness-bank check across ALL 7 Wave 16 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            m_s2 = ((4**8) - 1) // 3  # s=2: m=21845, nOdd=14563 (popcount 8 == 8, alt_trans 14 -> 4)
            n_s2 = (2 * m_s2 - 1) // 3
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_C39_COUPLED_K5_FARKAS_ESCAPE",
                    "seed": 4919,
                    "c39_coupled_bnd_topleft_val": 5,
                    "c39_coupled_t_toprow_strict_rules": 11,
                    "c39_w15_farkas_max_pos_excess": 13,
                    "c39_forced_t_zero_toprow_count": 12,
                    "c78_forced_t_zero_toprow_count": 24,
                    "kills_mechanisms": ["c39_coupled"],
                },
                {
                    "witness_id": "SYNTH_3VAR_POPCOUNT_INV_21845_TO_14563",
                    "seed": n_s2,
                    "next_compressed": m_s2,
                    "preimage_3var_even_sibling": 2 * m_s2,
                    "preimage_3var_shared_popcount": 8,
                    "preimage_3var_seed_bitlength": 14,
                    "preimage_3var_target_bitlength": 15,
                    "preimage_3var_seed_alt_trans": 4,
                    "preimage_3var_target_alt_trans": 14,
                    "kills_mechanisms": ["3var_res"],
                },
                {
                    "witness_id": "SYNTH_D13_CONE14_K210_M1",
                    "seed": 3 * (1 << 210) - 796_358_443,
                    "cousin_diamond13_next": (9 * (1 << 210) - 3 * 796_358_443 + 1) // 128,
                    "kills_mechanisms": ["phi2_on_diamond13"],
                },
                {
                    "witness_id": "SYNTH_HIGH8_PREFIX_LEN11_W9",
                    "core_word": [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1],
                    "q_index": 0,
                    "high8_prefix_weight9": 8,
                    "kills_mechanisms": ["pref8_w10"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_M1_12STEP_ONE_BLOCK_CYCLE",
                    "numerator": (3**12) - (2**12),
                    "denominator": (2**20) - (3**12),
                    "period_k": 20,
                    "weight_w": 12,
                    "m_blocks": 1,
                    "parity_vector": [1] * 12 + [0] * 8,
                    "kills_mechanisms": ["m1_12cyc"],
                },
                {
                    "witness_id": "SYNTH_BALANCED_5BLOCK_34_2_2_2_2_94",
                    "balanced_5block_params": [[34, 2], [34, 2], [34, 2], [34, 2], [34, 94]],
                    "kills_mechanisms": ["bal5_brox"],
                },
            ]
            det_4_7 = _rect_8x8_t2u4_m0_det(4, 7)
            col_4_7 = (1 << 22) * (3**8) * (7**4)
            row_4_7 = ((2**4) - 1) ** 4
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_RECT_8X8_T2U4_W4_K7_OVERLAP",
                    "W": 4,
                    "K": 7,
                    "rect_8x8_t2u4_quot_mod_row": (det_4_7 // col_4_7) % row_4_7,
                    "kills_mechanisms": ["rect8_ov"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w16.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthC39Coupled", _dynamic_pred_c39_w15_farkas_covers_coupled_t_toprow_or_pure_t_nonzero,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_C39_COUPLED_K5_FARKAS_ESCAPE"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "Synth3VarRes", _dynamic_pred_three_var_resonant_bp4_bt_half_preimage_weight,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_3VAR_POPCOUNT_INV_21845_TO_14563"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD13", _dynamic_pred_phi2_on_cousin_diamond13_outside_cones4to13,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D13_CONE14_K210_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthPref8W10", _dynamic_pred_prefix8_forces_len11_weight10,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_HIGH8_PREFIX_LEN11_W9"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthM112Cyc", _dynamic_pred_m1_no_one_block_11_to_15_odd_step_cycles,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_M1_12STEP_ONE_BLOCK_CYCLE"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthBal5Brox", _dynamic_pred_balanced_5block_three_pivot_ub_lt_3d,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("m1_q2_pos", "SYNTH_BALANCED_5BLOCK_34_2_2_2_2_94"))
            g7 = evaluate_hypothesis_against_witness_bank(
                "SynthRect8Ov", _dynamic_pred_laurent_rect_8x8_t2u4_unreduced_product_divides,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g7["minimal_failure"], ("log2_3_convergents", "SYNTH_RECT_8X8_T2U4_W4_K7_OVERLAP"))
            self.assertEqual(abs(det_4_7) % math.lcm(col_4_7, row_4_7), 0)

            # Verify primary ground-truth corruption detection across all 9 new Wave 16 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_COUPLED_R_BND_AND_T_TOPROW_FARKAS_ESCAPE", "c39_w15_farkas_max_pos_excess", 12),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_3VAR_POPCOUNT_INVARIANT_ALT_DROP_341_TO_227", "preimage_3var_shared_popcount", 6),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND13_CONE14_844424133773525_JUMP", "cousin_diamond13_steps_to_1", 23),
                ("z_pos_high_glide", "ZPOS_DYADIC_LEN11_WEIGHT9_HIGH_PREFIX_ESCAPE", "high8_escape_parity_weight", 10),
                ("m1_q2_pos", "M1_DP2_11CYCLE_175099_OVER_84997", "weight_w", 10),
                ("m1_q2_pos", "M1_BALANCED_5BLOCK_THREE_PIVOT_ESCAPE", "balanced_5block_h0", 999),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND13_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND13_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_RECT_8X8_T2U4_OVERLAP_AND_9X9_81_16_RESONANT", "rect_8x8_t2u4_quot_mod_row", 0),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w16_all9.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # Verify subtle secondary-field corruptions on Wave 16 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_COUPLED_R_BND_AND_T_TOPROW_FARKAS_ESCAPE", "c78_forced_t_zero_toprow_count", 23),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_3VAR_POPCOUNT_INVARIANT_ALT_DROP_341_TO_227", "preimage_3var_target_alt_trans", 7),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND13_CONE14_844424133773525_JUMP", "cousin_diamond13_next", 19_791_190_635_315),
                ("z_pos_high_glide", "ZPOS_DYADIC_LEN11_WEIGHT9_HIGH_PREFIX_ESCAPE", "high8_prefix_weight9", 9),
                ("m1_q2_pos", "M1_BALANCED_5BLOCK_THREE_PIVOT_ESCAPE", "balanced_5block_four_pivot_ub", 123),
                ("log2_3_convergents", "LAURENT_RECT_8X8_T2U4_OVERLAP_AND_9X9_81_16_RESONANT", "laurent_9x9_81_16_u1_det", 0),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w16_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # Verify bool-masquerading-as-int and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_C39_COUPLED_R_BND_AND_T_TOPROW_FARKAS_ESCAPE",
                    {"c39_coupled_bnd_topleft_val": True},
                    (),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_PREIMAGE_3VAR_POPCOUNT_INVARIANT_ALT_DROP_341_TO_227",
                    {"preimage_3var_seed_alt_trans": False},
                    (),
                ),
                (
                    "m1_q2_pos",
                    "M1_BALANCED_5BLOCK_THREE_PIVOT_ESCAPE",
                    {},
                    ("balanced_5block_four_pivot_ub",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_LEN11_WEIGHT9_HIGH_PREFIX_ESCAPE",
                    {},
                    ("high8_escape_parity_weight",),
                ),
                (
                    "log2_3_convergents",
                    "LAURENT_RECT_8X8_T2U4_OVERLAP_AND_9X9_81_16_RESONANT",
                    {"rect_8x8_t2u4_lcm_divides": 1},
                    (),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w16_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # Verify boundary/malformed-type corruptions return False cleanly without uncaught exceptions
            boundary_batches = (
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_LEN11_WEIGHT9_HIGH_PREFIX_ESCAPE", {"core_word": []}),
                    ("z_pos_high_glide", "ZPOS_PREIMAGE_3VAR_POPCOUNT_INVARIANT_ALT_DROP_341_TO_227", {"seed": "227"}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND13_1_OVER_7", {"denominator": 0}),
                    ("m1_q2_pos", "M1_BALANCED_5BLOCK_THREE_PIVOT_ESCAPE", {"x0": 17}),
                    ("log2_3_convergents", "LAURENT_RECT_8X8_T2U4_OVERLAP_AND_9X9_81_16_RESONANT", {"K": -1}),
                ],
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_LEN11_WEIGHT9_HIGH_PREFIX_ESCAPE", {"q_index": -1}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND13_1_OVER_7", {"x0": "1/3", "numerator": 1, "denominator": 3}),
                    ("m1_q2_pos", "M1_DP2_11CYCLE_175099_OVER_84997", {"parity_vector": "bad"}),
                    ("m3_supercritical", "M3_COUSIN_DIAMOND13_7X1_CYCLE5", {"multiplier_q": 2}),
                ],
                [
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND13_1_OVER_7", {"orbit": ["1/0"]}),
                    ("m1_q2_pos", "M1_BALANCED_5BLOCK_THREE_PIVOT_ESCAPE", {"balanced_5block_params": [[17, True], [17, 2], [17, 2], [17, 2], [17, 42]]}),
                ],
            )
            for idx_bc, batch_bc in enumerate(boundary_batches):
                bad_bc = copy.deepcopy(base_bank)
                for dom, wid, updates in batch_bc:
                    for item in bad_bc["domains"][dom]:
                        if item["witness_id"] == wid:
                            item.update(updates)
                bad_p_bc = Path(tmpdir) / f"corrupt_w16_boundary_{idx_bc}.json"
                bad_p_bc.write_text(json.dumps(bad_bc), encoding="utf-8")
                chk_bc = verify_witness_bank_ground_truth(bad_p_bc)
                self.assertFalse(chk_bc["all_witnesses_ground_truth_verified"])
                for _, wid, updates in batch_bc:
                    self.assertIn(wid, chk_bc["failed_witness_ids"], f"Missing failed ID {wid} on {updates}")

            # Verify dynamic predicate positive cases (coprime odd-W=3 8x8 product divides; all-ones [1]*9 + [0,1] passes w >= 10)
            det_3_5 = _rect_8x8_t2u4_m0_det(3, 5)
            col_3_5 = (1 << 22) * (3**8) * (7**4)
            row_3_5 = ((2**3) - 1) ** 4
            self.assertTrue(
                _dynamic_pred_laurent_rect_8x8_t2u4_unreduced_product_divides(
                    "log2_3_convergents",
                    {"W": 3, "K": 5, "rect_8x8_t2u4_quot_mod_row": (det_3_5 // col_3_5) % row_3_5},
                )
            )
            self.assertTrue(
                _dynamic_pred_prefix8_forces_len11_weight10(
                    "z_pos_high_glide",
                    {"core_word": [1] * 9 + [0, 1], "q_index": 0, "high8_prefix_weight9": 9},
                )
            )

        # Reviewer regression checks: u = 10..17 projective sieves (including p = 29 root at u = 10),
        # s = 16 Hensel + 4-pivot balanced m = 5 constants (73,113 / 7,859), & exact BigInt uWinExp leaf bounds
        from collatz_analysis.cs_cegar_redteam import laurent_twobase_9x9_t3u3_det_matrix
        six_30 = (1 << 30) * (3**30)
        self.assertEqual(((4 * laurent_twobase_9x9_t3u3_det_matrix(8, 1, 10)) // six_30) % 29, 0)
        self.assertNotEqual(((4 * laurent_twobase_9x9_t3u3_det_matrix(8, 1, 10)) // six_30) % 43, 0)
        for u_hi in (15, 16, 17):
            self.assertEqual((u_hi + 2) // 4, 4)
            self.assertNotEqual(laurent_twobase_9x9_t3u3_det_matrix(81, 16, u_hi), 0)
        self.assertEqual(pow((3**10) * 3, -1, 1 << 16) * 3, 73_113)
        d_h5_chk = (1 << 80) - (3**50)
        ub4_h5_chk = (
            (3**40) * ((1 << 16) - 1)
            + (1 << 26)
            * (
                (3**30) * ((1 << 8) - 1)
                + (1 << 18) * ((3**20) * 3 + (1 << 12) * ((3**10) * 15))
            )
        )
        self.assertLess(7_859 * ub4_h5_chk, 73_113 * d_h5_chk)
        # Concrete BigInt check at B = 1 (mask = 0, 1) matching Lean's uWinExp(1, M, mask)
        b_chk = 1
        w_chk = 12
        b0_chk = (3**w_chk).bit_length()
        r6_chk = (b0_chk + 1) % 6
        delta_chk = 2 if r6_chk == 0 else (3 if r6_chk == 5 else (b0_chk + 1) % 2)
        q3_chk = ((1 << (b0_chk + 1 + delta_chk)) - 1) // 3
        m_chk = 6_377_332 + 8 * b_chk
        l_chk = m_chk - delta_chk
        leaves_b1 = set()
        for mask_chk in (0, 1):
            cur_mod = 3**15
            e_cur = l_chk - 1
            r_cur = (q3_chk * pow(2, e_cur, cur_mod)) % cur_mod
            st_0 = choose_ternary_carry_step(r_cur % 9, e_cur % 6, mask_chk)
            e_nxt = e_cur - st_0
            r_nxt = ((r_cur - pow(2, e_nxt, cur_mod)) % cur_mod) // 3
            rhs14 = (r_nxt - 3 * 19171 - (3**10)) % (3**14)
            e_dlog = 0 if (rhs14 % 3) == 1 else 1
            ord_c, mod_c = 2, 3
            for _ in range(1, 14):
                mod_n = mod_c * 3
                for dg in (0, 1, 2):
                    if pow(2, e_dlog + dg * ord_c, mod_n) == (rhs14 % mod_n):
                        e_dlog += dg * ord_c
                        break
                ord_c, mod_c = ord_c * 3, mod_n
            p_last = e_dlog + 2 * (3**13)
            c_exact = (3**3) * 19171 + (3**2) * (1 << p_last) + 3 * (1 << e_nxt) + (1 << (l_chk - 1))
            num_exact = (1 << (m_chk + b0_chk)) - c_exact
            self.assertEqual(num_exact % (3**w_chk), 0)
            y_leaf = num_exact // (3**w_chk)
            self.assertGreaterEqual(y_leaf, 1 << m_chk)
            self.assertLess(y_leaf, 1 << (m_chk + 1))
            self.assertEqual(y_leaf % 512, 511)
            self.assertEqual(y_leaf % 81, 1)
            leaves_b1.add(y_leaf)
        self.assertEqual(len(leaves_b1), 2)

    def test_wave16_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 71)
        self.assertGreaterEqual(res["theorems_audited"], 2457)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 622)
        self.assertTrue(any(Path(p).name == "Wave16WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave16WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w16_theorems = (
            "twosided_c39_c78_nonuniform_mixed_zerodiag_tr_impossibility",
            "coupled_r_boundary_and_t_toprow_d2_farkas_locks",
            "leftAnchoredDP2_no_1_to_15_cycles_and_three_block_locks",
            "laurent_rect_all_U_gt_T_joint_row_col_lcm_and_reduced_bound",
            "laurent_9x9_t3u3_higher_resonant_rays_and_log_zero_horizon",
            "m_block_recursive_p_pivot_brox_squeeze",
            "eventual_three_var_bitlength_popcount_alt_exp_impossibility",
            "cousin_diamond13_q6_noninteger_avoids_cone14",
            "cousin_diamond13_hensel_inv_and_nat_int_q6_agreement",
            "cousin_diamond13_outside_cones4to14_descent_and_mod33_nonreentry",
            "cousin_diamond13_cones4to14_exact_return",
            "cousin_diamond13_global_convergence",
            "cousin_diamond13_eleven_tier_cascade_and_laurent_impossibility",
            "cousin_diamond13_counter_model_separation",
            "markovShift_mod39366_bijection_and_prefix1_weight10_quadripartition",
            "dyadic_window_compressed_exponential_occupancy",
        )
        for thm in w16_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(
            ax_map["cousin_diamond13_counter_model_separation"],
            [],
            "Expected [] axioms on cousin_diamond13_counter_model_separation",
        )
        self.assertNotIn(
            "Classical.choice",
            ax_map["cousin_diamond13_q6_noninteger_avoids_cone14"],
            "Expected choice-free Q_(6)^+ avoidance on cousin_diamond13_q6_noninteger_avoids_cone14",
        )
        self.assertNotIn(
            "Classical.choice",
            ax_map["m_block_recursive_p_pivot_brox_squeeze"],
            "Expected choice-free recursive p-pivot squeeze on m_block_recursive_p_pivot_brox_squeeze",
        )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 16 Lean modules
        for w16_mod in ("Wave16WholeSpaceCore.lean", "Wave16WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w16_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w16_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w16_mod}: {import_lines}",
            )

        w16_src = (
            (pkg_dir / "CollatzFormal/Wave16WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave16WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w16_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w16_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w16_src)
        self.assertEqual(len(doc_matches), 16)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave16WholeSpaceCore.lean",
            "CollatzFormal/Wave16WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w16_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave16_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 16 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond13=True, D=True", out)
        self.assertLess(
            out.index("[Wave 15 Whole-Space Proof Loop]"),
            out.index("[Wave 16 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 16 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w16 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 129,
            "witness_bank_falsified_count": 56,
            "witness_bank_ground_truth_verified": True,
            "front_a_coupled_r_bnd_t_toprow_and_dp2_15cycle_threeblock": {
                "c39_c78_tr_cascade_collapse_verified": True,
                "coupled_r_bnd_and_t_toprow_cones_farkas_verified": False,
                "dp2_no_1_15_cycles_and_threeblock_locks_verified": True,
            },
            "front_b_rect_lcm_all_u_gt_t_9x9_rays_and_p_pivot_brox": {
                "rect_all_u_gt_t_row_vandermonde_and_joint_lcm_verified": True,
                "laurent_9x9_t3u3_higher_resonant_rays_verified": False,
                "recursive_p_pivot_brox_squeeze_verified": True,
            },
            "front_c_three_var_lpt_exp_and_diamond13": {
                "three_var_lpt_all_octant_barriers_verified": False,
                "cousin_diamond13_outside_cones4to14_descent_verified": True,
                "cousin_diamond13_cone14_11tier_cascade_verified": False,
                "cousin_diamond13_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond13_countermodels_verified": True,
            },
            "front_d_markov_mod39366_and_compressed_exponential_occupancy": {
                "markov_mod39366_and_prefix1_weight10_quadripartition_verified": False,
                "compressed_exponential_dyadic_occupancy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave16_whole_space_campaign",
            return_value=failed_w16,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond13=False, D=False", buf_fail.getvalue())


class TestWave17WholeSpaceCampaign(unittest.TestCase):
    """Comprehensive Wave 17 whole-space campaign, edge-case, witness-corruption, Lean 4 axiom, and CLI tests."""

    def test_wave17_whole_space_campaign_and_package_exports(self) -> None:
        import collatz_analysis
        from collatz_analysis import (
            audit_w17_front_a_bidirectional_b_t_and_dp2_20cycle_all_m,
            audit_w17_front_b_rect_dominance_12x12_t4u3_and_6block_brox,
            audit_w17_front_c_four_var_runs_2gram_exp_and_diamond14,
            audit_w17_front_d_markov_mod118098_and_243x_steeper_exponential_occupancy,
            binary_two_grams,
            choose_two_step_ternary_carry_27,
            cousin_diamond14_block_return,
            cousin_diamond14_step_int,
            cousin_diamond14_step_q6,
            generate_full_proof_suite_report,
            is_diamond14_cone15,
            laurent_twobase_12x12_t4u3_det_closed_u1,
            laurent_twobase_12x12_t4u3_det_matrix,
            load_witness_bank,
            run_wave17_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )

        w17_exports = (
            "audit_w17_front_a_bidirectional_b_t_and_dp2_20cycle_all_m",
            "audit_w17_front_b_rect_dominance_12x12_t4u3_and_6block_brox",
            "audit_w17_front_c_four_var_runs_2gram_exp_and_diamond14",
            "audit_w17_front_d_markov_mod118098_and_243x_steeper_exponential_occupancy",
            "binary_two_grams",
            "choose_bottom_3bit_collision_177147",
            "choose_two_step_ternary_carry_27",
            "cousin_diamond14_block_return",
            "cousin_diamond14_step_int",
            "cousin_diamond14_step_q6",
            "is_diamond14_cone15",
            "laurent_twobase_12x12_t4u3_det_closed_u1",
            "laurent_twobase_12x12_t4u3_det_matrix",
            "run_wave17_whole_space_campaign",
        )
        for sym in w17_exports:
            self.assertIn(sym, collatz_analysis.__all__)
            self.assertTrue(callable(getattr(collatz_analysis, sym)))

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 60)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 31)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 17)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 26)
        total_wits = sum(len(v) for v in bank["domains"].values())
        self.assertGreaterEqual(total_wits, 138)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 60)

        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W17_H1_BIDIRECTIONAL_B_AND_T_D2_CONES_AND_OMEGA11_DIAMOND14_BARRIER",
            "W17_H2_TWELVE_BY_TWELVE_T4U3_CONE_POSITIVITY_AND_FOUR_PIVOT_6BLOCK_BROX",
            "W17_H3_FOUR_VAR_ONE_RUNS_AND_COMPLETE_2GRAM_EXP_PREIMAGE_WEIGHTS",
            "W17_H4_LEN9_PREFIX_WEIGHT11_EXHAUSTION_AND_TERNARY_CARRY_DEFICIT_INVARIANCE",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 138)
        self.assertEqual(truth["failed_witness_ids"], ())

        w17 = run_wave17_whole_space_campaign()
        self.assertTrue(w17["passed"])
        self.assertEqual(w17["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w17["universality_gate_passed"])
        self.assertGreaterEqual(w17["witness_bank_total_entries"], 138)
        self.assertGreaterEqual(w17["witness_bank_falsified_count"], 60)

        fa = audit_w17_front_a_bidirectional_b_t_and_dp2_20cycle_all_m()
        self.assertTrue(fa["c39_c78_b_subdiag_cascade_collapse_verified"])
        self.assertTrue(fa["simultaneous_bidirectional_b_and_t_cones_farkas_verified"])
        self.assertTrue(fa["dp2_no_1_20_cycles_and_all_m_block_locks_verified"])

        fb = audit_w17_front_b_rect_dominance_12x12_t4u3_and_6block_brox()
        self.assertTrue(fb["rect_coprime_exact_product_and_factorial_dominance_verified"])
        self.assertTrue(fb["laurent_12x12_t4u3_cone_flip_and_exact_u1_zero_locus_verified"])
        self.assertTrue(fb["all_rotation_cyclic_brox_and_multiprime_6block_verified"])

        fc = audit_w17_front_c_four_var_runs_2gram_exp_and_diamond14()
        self.assertTrue(fc["four_var_runs_and_2gram_syzygies_verified"])
        self.assertTrue(fc["cousin_diamond14_outside_cones4to15_descent_verified"])
        self.assertTrue(fc["cousin_diamond14_cone15_12tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond14_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond14_countermodels_verified"])

        fd = audit_w17_front_d_markov_mod118098_and_243x_steeper_exponential_occupancy()
        self.assertTrue(fd["markov_mod118098_and_mod1024_prefix54_lift_verified"])
        self.assertTrue(fd["all27_len9_escapes_verified"])
        self.assertTrue(fd["compressed_243x_steeper_slope_exponential_occupancy_verified"])
        self.assertTrue(fd["sub500_3bit_collision_steeper_slope_exponential_occupancy_verified"])
        self.assertLessEqual(fd["sub500_min_m0"], 500)
        self.assertEqual(fd["sub500_min_m0"], 360)

        # Sanity-check imported callables directly
        self.assertEqual(binary_two_grams(1), (0, 0, 0, 0))
        self.assertEqual(laurent_twobase_12x12_t4u3_det_closed_u1(1, 4), 0)
        self.assertEqual(
            laurent_twobase_12x12_t4u3_det_matrix(3, 5, 1),
            laurent_twobase_12x12_t4u3_det_closed_u1(3, 5),
        )
        self.assertTrue(is_diamond14_cone15(6_755_390_946_565_685))
        self.assertEqual(cousin_diamond14_step_int(6_755_390_946_565_685), 633_317_901_240_533)
        self.assertEqual(cousin_diamond14_block_return(6_755_390_946_565_685), (28, 1))
        self.assertEqual(cousin_diamond14_step_q6(1), 2)
        self.assertEqual(len(choose_two_step_ternary_carry_27(1, 0, 0)), 2)

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave17_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave17_whole_space_campaign"]["passed"])

    def test_wave17_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import math
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_balanced_6block_four_pivot_ub_lt_3d,
            _dynamic_pred_c39_w16_farkas_covers_bidirectional_btr_or_b_subdiag_nonzero,
            _dynamic_pred_four_var_runs_and_2gram_resonant_preimage_weight,
            _dynamic_pred_laurent_12x12_t4u3_cone_pos_or_u2_coprime_product_divides,
            _dynamic_pred_len9_prefix_forces_weight11,
            _dynamic_pred_m1_no_one_block_16_to_20_odd_step_cycles,
            _dynamic_pred_phi2_on_cousin_diamond14_outside_cones4to14,
            binary_alt_transitions,
            binary_one_runs,
            binary_two_grams,
            choose_bottom_3bit_collision_177147,
            choose_two_step_ternary_carry_27,
            cousin_diamond2_phi,
            cousin_diamond13_step_q6,
            cousin_diamond14_block_return,
            cousin_diamond14_step_int,
            cousin_diamond14_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond13_cone14,
            is_diamond14_cone15,
            laurent_twobase_12x12_t4u3_det_closed_u1,
            laurent_twobase_12x12_t4u3_det_matrix,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # 1. Binary 2-gram & 1-run syzygy boundary/edge cases + error paths
        self.assertEqual(binary_two_grams(0), (0, 0, 0, 0))
        self.assertEqual(binary_two_grams(1), (0, 0, 0, 0))
        self.assertEqual(binary_two_grams(2), (0, 0, 1, 0))
        self.assertEqual(binary_two_grams(3), (0, 0, 0, 1))
        self.assertEqual(binary_two_grams(4), (1, 0, 1, 0))
        for n_chk in range(1, 65):
            l_c = n_chk.bit_length()
            p_c = n_chk.bit_count()
            t_c = binary_alt_transitions(n_chk)
            r_c = binary_one_runs(n_chk)
            c00, c01, c10, c11 = binary_two_grams(n_chk)
            b0 = n_chk & 1
            self.assertEqual(2 * r_c, t_c + 1 + b0)
            self.assertEqual(c00 + c01 + c10 + c11 + 1, l_c)
            self.assertEqual(2 * c10, t_c + (1 - b0))
            self.assertEqual(2 * c01 + (1 - b0), t_c)
            self.assertEqual(2 * c11 + t_c + 1 + b0, 2 * p_c)
            self.assertEqual(2 * c00 + 2 * p_c + t_c + (1 - b0), 2 * l_c)
        for bad_n in (-1, -5, True, False, 1.5, "5"):
            with self.assertRaises(ValueError):
                binary_two_grams(bad_n)  # type: ignore[arg-type]

        # 2. Rank-3 order-4 12x12 (T=4, U=3) closed form, cone flip, zero ray, & error paths
        self.assertEqual(laurent_twobase_12x12_t4u3_det_closed_u1(0, 0), 0)
        self.assertEqual(laurent_twobase_12x12_t4u3_det_closed_u1(5, 0), 0)
        self.assertEqual(laurent_twobase_12x12_t4u3_det_closed_u1(1, 4), 0)
        self.assertEqual(laurent_twobase_12x12_t4u3_det_closed_u1(3, 12), 0)
        self.assertEqual(
            laurent_twobase_12x12_t4u3_det_matrix(1, 4, 2),
            -15_742_910_792_136_445_715_997_717_744_844_800_000_000,
        )
        self.assertEqual(
            laurent_twobase_12x12_t4u3_det_matrix(2, 8, 2),
            (2**18) * laurent_twobase_12x12_t4u3_det_matrix(1, 4, 2),
        )
        self.assertEqual(laurent_twobase_12x12_t4u3_det_matrix(3, 5, 1), -1_008_815_432_152_374_000)
        self.assertGreater(laurent_twobase_12x12_t4u3_det_matrix(3, 5, 2), 0)
        self.assertGreater(laurent_twobase_12x12_t4u3_det_matrix(5, 8, 1), 0)
        for bad_wk in ((0, 1, 1), (1, 0, 1), (1, 1, 0), (-1, 2, 1), (True, 2, 1), (2, False, 1), (2, 3, "1")):
            with self.assertRaises(ValueError):
                laurent_twobase_12x12_t4u3_det_matrix(*bad_wk)  # type: ignore[arg-type]
        for bad_cl in ((-1, 2), (2, -1), (True, 2), (2, False), ("2", 3)):
            with self.assertRaises(ValueError):
                laurent_twobase_12x12_t4u3_det_closed_u1(*bad_cl)  # type: ignore[arg-type]

        # 3. Exhaustive spec & error-path checks on choose_two_step_ternary_carry_27
        for r27 in [v for v in range(27) if v % 3 != 0]:
            for e18 in range(18):
                pairs_4 = [choose_two_step_ternary_carry_27(r27, e18, tb) for tb in range(4)]
                self.assertEqual(len(set(pairs_4)), 4)
                for s1, s2 in pairs_4:
                    self.assertGreaterEqual(s1, 1)
                    self.assertGreaterEqual(s2, 1)
                    self.assertGreaterEqual(s1 + s2, 4)
                    self.assertLessEqual(s1 + s2, 11)
                    e1_m = (e18 - s1) % 18
                    d1_m = (r27 - pow(2, e1_m, 27)) % 27
                    self.assertEqual(d1_m % 3, 0)
                    r1_9 = (d1_m // 3) % 9
                    self.assertNotEqual(r1_9 % 3, 0)
                    e2_m = (e1_m - s2) % 6
                    self.assertIn((r1_9 - pow(2, e2_m, 9)) % 9, (3, 6))
        for bad_r27 in (-1, 0, 3, 9, 18, 27, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_two_step_ternary_carry_27(bad_r27, 0, 0)  # type: ignore[arg-type]
        for bad_e18 in (-1, 18, True, False, 1.5):
            with self.assertRaises(ValueError):
                choose_two_step_ternary_carry_27(1, bad_e18, 0)  # type: ignore[arg-type]
        for bad_tb in (-1, 4, True, False, "0"):
            with self.assertRaises(ValueError):
                choose_two_step_ternary_carry_27(1, 0, bad_tb)  # type: ignore[arg-type]

        for k_chk in (0, 1, 161, 162, 118_097):
            e3_b, e2_b, e1_b = choose_bottom_3bit_collision_177147(k_chk)
            self.assertGreaterEqual(e3_b, 9)
            self.assertLess(e3_b, e2_b)
            self.assertLess(e2_b, e1_b)
            self.assertLessEqual(e1_b, 337)
            self.assertEqual(
                (pow(2, e1_b, 177_147) + 3 * pow(2, e2_b, 177_147) + 9 * pow(2, e3_b, 177_147)) % 177_147,
                pow(2, k_chk, 177_147),
            )
        for bad_k177 in (-1, 118_098, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_bottom_3bit_collision_177147(bad_k177)  # type: ignore[arg-type]

        # 4. Boundary & 12-tier /32 cascade checks for T_diamond14 and Cone 15
        self.assertFalse(is_diamond14_cone15(2_251_791_319_195_189))
        self.assertFalse(is_diamond14_cone15(6_755_390_946_565_684))
        self.assertTrue(is_diamond14_cone15(6_755_390_946_565_685))  # 2^51 * 3 - 8494490059 (minimal Cone 15)
        self.assertFalse(is_diamond14_cone15((1 << 51) * 15 - 8_494_490_059))  # coprime23 == 5 != 1
        self.assertFalse(is_diamond14_cone15((1 << 51) * 5 - 8_494_490_059))  # x % 3 == 0 != 2
        y_c14 = cousin_diamond14_step_int(6_755_390_946_565_685)
        self.assertEqual(y_c14, 633_317_901_240_533)
        self.assertTrue(is_diamond13_cone14(y_c14))
        self.assertGreater(cousin_diamond2_phi(y_c14), cousin_diamond2_phi(6_755_390_946_565_685))
        self.assertEqual(cousin_diamond14_step_int(633_317_901_240_533), 14_843_388_310_325)
        self.assertEqual(cousin_diamond14_block_return(6_755_390_946_565_685), (28, 1))
        self.assertEqual(cousin_diamond14_block_return(13_510_790_387_621_429), (25, 1))
        self.assertEqual(cousin_diamond14_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond14_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond14_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond14_step_int(-1), -1)
        self.assertEqual(cousin_diamond14_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond14_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        # Non-integer Q_(6)^+ rationals ALWAYS bypass Cone 15
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond14_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, 6_755_390_946_565_685, 13_510_790_387_621_429, 6_755_390_946_565_685 * den + 2):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond14_step_q6(f_q6),
                        cousin_diamond13_step_q6(f_q6),
                    )
        for n_int in (1, 2, 3, 27, 6_755_390_946_565_685, 13_510_790_387_621_429):
            self.assertEqual(
                cousin_diamond14_step_q6(Fraction(n_int, 1)),
                Fraction(cousin_diamond14_step_int(n_int), 1),
            )

        # Error-path validation across T_diamond14 primitives (including strict bool rejection)
        for bad_x in (True, False, 2.5, "6755390946565685"):
            with self.assertRaises(ValueError):
                is_diamond14_cone15(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond14_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond14_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond14_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond14_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond14_step_q6(bad_frac)

        # 5. Synthetic witness-bank check across ALL 7 Wave 17 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            m_s2 = ((4**8) - 1) // 3  # s=2: m=21845, nOdd=14563 (popcount 8 == 8, one_runs 3 -> 8)
            n_s2 = (2 * m_s2 - 1) // 3
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_C39_BI_BTR_K7_FARKAS_ESCAPE",
                    "seed": 4919,
                    "c39_bi_btr_topleft_val": 7,
                    "c39_bi_btr_strict_rules": 18,
                    "c78_bi_btr_strict_rules": 36,
                    "c39_w16_c1_farkas_max_pos_excess": 13,
                    "c39_w16_c2_farkas_max_pos_excess": 10,
                    "c39_forced_b_zero_subdiag_count": 9,
                    "c78_forced_b_zero_subdiag_count": 18,
                    "kills_mechanisms": ["c39_bi_btr"],
                },
                {
                    "witness_id": "SYNTH_4VAR_RUNS_2GRAM_21845_TO_14563",
                    "seed": n_s2,
                    "next_compressed": m_s2,
                    "preimage_4var_shared_popcount": 8,
                    "preimage_4var_seed_one_runs": 3,
                    "kills_mechanisms": ["4var_2gram"],
                },
                {
                    "witness_id": "SYNTH_D14_CONE15_K69_M1",
                    "seed": 3 * (1 << 69) - 8_494_490_059,
                    "cousin_diamond14_next": (9 * (1 << 69) - 3 * 8_494_490_059 + 1) // 32,
                    "kills_mechanisms": ["phi2_on_diamond14"],
                },
                {
                    "witness_id": "SYNTH_ALLONES9_LEN165_W10",
                    "core_word": [1] * 9 + [0] * 155 + [1],
                    "q_index": 0,
                    "allones9_prefix_weight9": 9,
                    "kills_mechanisms": ["allones9_w11"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_M1_18STEP_ONE_BLOCK_CYCLE",
                    "numerator": (3**18) - (2**18),
                    "denominator": (2**29) - (3**18),
                    "period_k": 29,
                    "weight_w": 18,
                    "m_blocks": 1,
                    "parity_vector": [1] * 18 + [0] * 11,
                    "kills_mechanisms": ["m1_18cyc"],
                },
                {
                    "witness_id": "SYNTH_BALANCED_6BLOCK_34_2_2_2_2_2_112",
                    "balanced_6block_params": [[34, 2], [34, 2], [34, 2], [34, 2], [34, 2], [34, 112]],
                    "kills_mechanisms": ["bal6_brox"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_LAURENT_12X12_T4U3_3_5_FLIP",
                    "W": 3,
                    "K": 5,
                    "laurent_12x12_t4u3_3_5_u1_det": laurent_twobase_12x12_t4u3_det_matrix(3, 5, 1),
                    "laurent_12x12_t4u3_5_8_u1_det": laurent_twobase_12x12_t4u3_det_matrix(5, 8, 1),
                    "kills_mechanisms": ["laur12_flip"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w17.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthC39BiBTR", _dynamic_pred_c39_w16_farkas_covers_bidirectional_btr_or_b_subdiag_nonzero,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_C39_BI_BTR_K7_FARKAS_ESCAPE"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "Synth4Var2Gram", _dynamic_pred_four_var_runs_and_2gram_resonant_preimage_weight,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_4VAR_RUNS_2GRAM_21845_TO_14563"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD14", _dynamic_pred_phi2_on_cousin_diamond14_outside_cones4to14,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D14_CONE15_K69_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthAllOnes9W11", _dynamic_pred_len9_prefix_forces_weight11,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_ALLONES9_LEN165_W10"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthM118Cyc", _dynamic_pred_m1_no_one_block_16_to_20_odd_step_cycles,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_M1_18STEP_ONE_BLOCK_CYCLE"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthBal6Brox", _dynamic_pred_balanced_6block_four_pivot_ub_lt_3d,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("m1_q2_pos", "SYNTH_BALANCED_6BLOCK_34_2_2_2_2_2_112"))
            g7 = evaluate_hypothesis_against_witness_bank(
                "SynthLaur12Flip", _dynamic_pred_laurent_12x12_t4u3_cone_pos_or_u2_coprime_product_divides,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g7["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_12X12_T4U3_3_5_FLIP"))

            # 6. Verify primary ground-truth corruption detection across ALL 9 new Wave 17 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_BIDIRECTIONAL_B_AND_T_D2_FARKAS_ESCAPE", "c39_w16_c2_farkas_max_pos_excess", 9),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_4VAR_RUNS_AND_2GRAM_341_TO_227", "preimage_4var_seed_one_runs", 4),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND14_CONE15_6755390946565685_JUMP", "cousin_diamond14_steps_to_1", 24),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES9_WEIGHT10_PREFIX_ESCAPE", "allones9_escape_parity_weight", 11),
                ("m1_q2_pos", "M1_DP2_17CYCLE_129009091_OVER_5077565", "weight_w", 16),
                ("m1_q2_pos", "M1_BALANCED_6BLOCK_FOUR_PIVOT_ESCAPE", "balanced_6block_h0", 999),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND14_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND14_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_12X12_T4U3_CONE_FLIP_AND_RECT_U2_OVERLAP", "laurent_12x12_t4u3_1_4_u1_det", 1),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w17_all9.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # 7. Verify subtle secondary-field corruptions on Wave 17 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_BIDIRECTIONAL_B_AND_T_D2_FARKAS_ESCAPE", "c78_forced_b_zero_subdiag_count", 17),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_4VAR_RUNS_AND_2GRAM_341_TO_227", "preimage_2gram_target", [0, 4, 4, 1]),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND14_CONE15_6755390946565685_JUMP", "cousin_diamond14_next", 633_317_901_240_531),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES9_WEIGHT10_PREFIX_ESCAPE", "allones9_prefix_weight9", 8),
                ("m1_q2_pos", "M1_BALANCED_6BLOCK_FOUR_PIVOT_ESCAPE", "balanced_6block_five_pivot_ub", 123),
                ("log2_3_convergents", "LAURENT_12X12_T4U3_CONE_FLIP_AND_RECT_U2_OVERLAP", "rect_12x12_t3u4_5_8_u2_quot_mod_row", 0),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w17_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # 8. Verify bool-masquerading-as-int and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_C39_BIDIRECTIONAL_B_AND_T_D2_FARKAS_ESCAPE",
                    {"c39_bi_btr_topleft_val": True},
                    (),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_PREIMAGE_4VAR_RUNS_AND_2GRAM_341_TO_227",
                    {"preimage_4var_seed_one_runs": False},
                    (),
                ),
                (
                    "m1_q2_pos",
                    "M1_BALANCED_6BLOCK_FOUR_PIVOT_ESCAPE",
                    {},
                    ("balanced_6block_five_pivot_ub",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_ALLONES9_WEIGHT10_PREFIX_ESCAPE",
                    {},
                    ("allones9_escape_parity_weight",),
                ),
                (
                    "log2_3_convergents",
                    "LAURENT_12X12_T4U3_CONE_FLIP_AND_RECT_U2_OVERLAP",
                    {"rect_12x12_t3u4_5_8_u2_lcm_divides": 1},
                    (),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w17_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # 9. Verify boundary/malformed-type corruptions return False cleanly without uncaught exceptions
            boundary_batches = (
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES9_WEIGHT10_PREFIX_ESCAPE", {"core_word": []}),
                    ("z_pos_high_glide", "ZPOS_PREIMAGE_4VAR_RUNS_AND_2GRAM_341_TO_227", {"seed": "227"}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND14_1_OVER_7", {"denominator": 0}),
                    ("m1_q2_pos", "M1_BALANCED_6BLOCK_FOUR_PIVOT_ESCAPE", {"x0": 17}),
                    ("log2_3_convergents", "LAURENT_12X12_T4U3_CONE_FLIP_AND_RECT_U2_OVERLAP", {"K": -1}),
                ],
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES9_WEIGHT10_PREFIX_ESCAPE", {"q_index": -1}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND14_1_OVER_7", {"x0": "1/3", "numerator": 1, "denominator": 3}),
                    ("m1_q2_pos", "M1_DP2_17CYCLE_129009091_OVER_5077565", {"parity_vector": "bad"}),
                    ("m3_supercritical", "M3_COUSIN_DIAMOND14_7X1_CYCLE5", {"multiplier_q": 2}),
                ],
                [
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND14_1_OVER_7", {"orbit": ["1/0"]}),
                    ("m1_q2_pos", "M1_BALANCED_6BLOCK_FOUR_PIVOT_ESCAPE", {"balanced_6block_params": [[17, True], [17, 2], [17, 2], [17, 2], [17, 2], [17, 50]]}),
                ],
            )
            for idx_bc, batch_bc in enumerate(boundary_batches):
                bad_bc = copy.deepcopy(base_bank)
                for dom, wid, updates in batch_bc:
                    for item in bad_bc["domains"][dom]:
                        if item["witness_id"] == wid:
                            item.update(updates)
                bad_p_bc = Path(tmpdir) / f"corrupt_w17_boundary_{idx_bc}.json"
                bad_p_bc.write_text(json.dumps(bad_bc), encoding="utf-8")
                chk_bc = verify_witness_bank_ground_truth(bad_p_bc)
                self.assertFalse(chk_bc["all_witnesses_ground_truth_verified"])
                for _, wid, updates in batch_bc:
                    self.assertIn(wid, chk_bc["failed_witness_ids"], f"Missing failed ID {wid} on {updates}")

            # 9b. Adversarial non-Wave-17 string/bool/partial-schema corruptions across all domains
            cross_domain_adv_batches = (
                (
                    ("log2_3_convergents", "PADE_SMOOTH_PAIR_1_4_AND_1_3_N6", {"a1": "bad_frac"}, ()),
                    ("log2_3_convergents", "BEUKERS_RHIN_2D_CONST_ELIM_N5_AND_NONSEP_EXPLOSION", {"beukers_degree_n": True}, ()),
                    ("log2_3_convergents", "LAURENT_12X12_T4U3_CONE_FLIP_AND_RECT_U2_OVERLAP", {}, ("abs_gap",)),
                    ("m2_z_neg", "M2_NEG43_GARDEN_OF_EDEN", {"next_odd": "bad_int"}, ()),
                    ("m1_q2_pos", "M1_DP2_17CYCLE_129009091_OVER_5077565", {}, ("parity_vector",)),
                    ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND14_CONE15_6755390946565685_JUMP", {"seed": -1}, ()),
                    ("z_pos_high_glide", "ZPOS_C39_BIDIRECTIONAL_B_AND_T_D2_FARKAS_ESCAPE", {}, ("compressed_steps_to_1",)),
                ),
                (
                    ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND14_CONE15_6755390946565685_JUMP", {}, ("cousin_diamond14_steps_to_1",)),
                ),
                (
                    ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND14_CONE15_6755390946565685_JUMP", {}, ("phi_diamond2_next",)),
                ),
            )
            for idx_adv, batch_adv in enumerate(cross_domain_adv_batches):
                bad_adv = copy.deepcopy(base_bank)
                for dom_a, wid_a, upd_a, drop_a in batch_adv:
                    matched_a = False
                    for item in bad_adv["domains"][dom_a]:
                        if item["witness_id"] == wid_a:
                            matched_a = True
                            item.update(upd_a)
                            for dk_a in drop_a:
                                item.pop(dk_a, None)
                    self.assertTrue(matched_a, f"Missing target witness_id {wid_a}")
                bad_p_adv = Path(tmpdir) / f"corrupt_w17_adv_{idx_adv}.json"
                bad_p_adv.write_text(json.dumps(bad_adv), encoding="utf-8")
                chk_adv = verify_witness_bank_ground_truth(bad_p_adv)
                self.assertFalse(chk_adv["all_witnesses_ground_truth_verified"])
                for _, wid_a, _, _ in batch_adv:
                    self.assertIn(wid_a, chk_adv["failed_witness_ids"])

            # 10. Dynamic predicate positive checks (5, 8 > 0 on 12x12 T4U3; [1]*11 passes w >= 11)
            self.assertTrue(
                _dynamic_pred_laurent_12x12_t4u3_cone_pos_or_u2_coprime_product_divides(
                    "log2_3_convergents",
                    {
                        "W": 5,
                        "K": 8,
                        "laurent_12x12_t4u3_3_5_u1_det": laurent_twobase_12x12_t4u3_det_matrix(5, 8, 1),
                        "laurent_12x12_t4u3_5_8_u1_det": laurent_twobase_12x12_t4u3_det_matrix(5, 8, 1),
                    },
                )
            )
            self.assertTrue(
                _dynamic_pred_len9_prefix_forces_weight11(
                    "z_pos_high_glide",
                    {"core_word": [1] * 11, "q_index": 0, "allones9_prefix_weight9": 9},
                )
            )

        # 11. Concrete BigInt leaf check at B = 1 (mask = 0, 1) matching Lean's uWinExp17(1, 26271, mask)
        b_chk = 1
        k2_chk = 1
        w_chk = 10
        b0_chk = (3**w_chk).bit_length()
        delta2_chk = next(d_v for d_v in (2, 3, 4, 5) if ((b0_chk + 1 + d_v) % 6) in (2, 4))
        a_chk = b0_chk + delta2_chk
        q3_chk = ((1 << (a_chk + 1)) - 1) // 3
        m_chk = 26_265 + 6 * b_chk
        l_chk = m_chk - delta2_chk
        leaves_w17 = set()
        for mask_chk in (0, 1):
            cur_mod = 3 ** (2 * k2_chk + 9)
            e_cur = l_chk - 1
            r_cur = (q3_chk * pow(2, e_cur, cur_mod)) % cur_mod
            s1_c, s2_c = choose_two_step_ternary_carry_27(r_cur % 27, e_cur % 18, mask_chk)
            e1_c = e_cur - s1_c
            r1_c = ((r_cur - pow(2, e1_c, cur_mod)) % cur_mod) // 3
            cur_mod //= 3
            e2_c = e1_c - s2_c
            r2_c = ((r1_c % cur_mod - pow(2, e2_c, cur_mod)) % cur_mod) // 3
            cur_mod //= 3
            self.assertEqual(cur_mod, 3**9)
            rhs9_c = (r2_c - (3 * 1085 + 7 * (3**7))) % (3**9)
            e_dlog = 0 if (rhs9_c % 3) == 1 else 1
            ord_c, mod_c = 2, 3
            for _ in range(1, 9):
                mod_n = mod_c * 3
                for dg in (0, 1, 2):
                    if pow(2, e_dlog + dg * ord_c, mod_n) == (rhs9_c % mod_n):
                        e_dlog += dg * ord_c
                        break
                ord_c, mod_c = ord_c * 3, mod_n
            p_last = 2 * (3**8) + e_dlog
            c_exact = (3**4) * 1085 + (3**3) * (1 << p_last) + (3**2) * (1 << e2_c) + 3 * (1 << e1_c) + (1 << (l_chk - 1))
            num_exact = (1 << (l_chk + a_chk)) - c_exact
            self.assertEqual(num_exact % (3**w_chk), 0)
            y_leaf = num_exact // (3**w_chk)
            self.assertGreaterEqual(y_leaf, 1 << m_chk)
            self.assertLess(y_leaf, 1 << (m_chk + 1))
            self.assertEqual(y_leaf % 512, 507)
            self.assertEqual(y_leaf % 9, 7)
            leaves_w17.add(y_leaf)
        self.assertEqual(len(leaves_w17), 2)

        # 12. Concrete BigInt leaf check at sub-500 M = 366 <= 500 matching Lean's uWinExp17Low(1, 366, mask)
        w_low = 12
        b0_low = (3**w_low).bit_length()
        delta2_low = next(d_v for d_v in (2, 3, 4, 5) if ((b0_low + 1 + d_v) % 6) in (2, 4))
        a_low = b0_low + delta2_low
        q3_low = ((1 << (a_low + 1)) - 1) // 3
        m_low = 366
        self.assertLessEqual(m_low, 500)
        l_low = m_low - delta2_low
        leaves_low = set()
        for mask_low in (0, 1):
            cur_mod = 3**13
            e_cur = l_low - 1
            r_cur = (q3_low * pow(2, e_cur, cur_mod)) % cur_mod
            s1_l, s2_l = choose_two_step_ternary_carry_27(r_cur % 27, e_cur % 18, mask_low)
            e1_l = e_cur - s1_l
            r1_l = ((r_cur - pow(2, e1_l, cur_mod)) % cur_mod) // 3
            cur_mod //= 3
            e2_l = e1_l - s2_l
            r2_l = ((r1_l % cur_mod - pow(2, e2_l, cur_mod)) % cur_mod) // 3
            cur_mod //= 3
            self.assertEqual(cur_mod, 3**11)
            rhs11_l = (r2_l - (27 * 1085 + 7 * (3**9))) % (3**11)
            k_dl_l = 0 if (rhs11_l % 3) == 1 else 1
            ord_l, mod_l = 2, 3
            for _ in range(1, 11):
                mod_nl = mod_l * 3
                for dg_l in (0, 1, 2):
                    if pow(2, k_dl_l + dg_l * ord_l, mod_nl) == (rhs11_l % mod_nl):
                        k_dl_l += dg_l * ord_l
                        break
                ord_l, mod_l = ord_l * 3, mod_nl
            eb3, eb2, eb1 = choose_bottom_3bit_collision_177147(k_dl_l)
            c_low = (
                (3**6) * 1085
                + (3**5) * (1 << eb3)
                + (3**4) * (1 << eb2)
                + (3**3) * (1 << eb1)
                + (3**2) * (1 << e2_l)
                + 3 * (1 << e1_l)
                + (1 << (l_low - 1))
            )
            num_low = (1 << (l_low + a_low)) - c_low
            self.assertEqual(num_low % (3**w_low), 0)
            y_low = num_low // (3**w_low)
            self.assertGreaterEqual(y_low, 1 << m_low)
            self.assertLess(y_low, 1 << (m_low + 1))
            self.assertEqual(y_low % 512, 507)
            self.assertEqual(y_low % 9, 7)
            leaves_low.add(y_low)
        self.assertEqual(len(leaves_low), 2)
        self.assertEqual(math.gcd((1 << 65) - (3**41), 7), 1)
        self.assertEqual(pow((3**7) * 7, -1, 1 << 9) * 7, 1827)

    def test_wave17_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 73)
        self.assertGreaterEqual(res["theorems_audited"], 2477)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 623)
        self.assertTrue(any(Path(p).name == "Wave17WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave17WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w17_theorems = (
            "twosided_c39_c78_bidirectional_b_and_t_toprow_impossibility",
            "simultaneous_bidirectional_b_and_t_d2_farkas_locks",
            "leftAnchoredDP2_no_1_to_20_cycles_and_all_m_block_locks",
            "laurent_rect_coprime_exact_product_and_factorial_dominance",
            "laurent_12x12_t4u3_cone_flip_and_exact_u1_zero_locus",
            "m_block_all_rotation_cyclic_brox_and_multiprime_elimination",
            "binary_runs_and_2gram_syzygies",
            "preimage_weight_square_preserves_superharmonicity",
            "eventual_four_var_runs_and_complete_2gram_exp_impossibility",
            "cousin_diamond14_q6_noninteger_avoids_cone15",
            "cousin_diamond14_hensel_inv_and_nat_int_q6_agreement",
            "cousin_diamond14_outside_cones4to15_descent_and_mod117_nonreentry",
            "cousin_diamond14_cones4to15_exact_return",
            "cousin_diamond14_global_convergence",
            "cousin_diamond14_twelve_tier_cascade_and_laurent_impossibility",
            "cousin_diamond14_counter_model_separation",
            "markovShift_mod118098_bijection_and_mod1024_prefix54_lift",
            "ternary_carry_deficit_invariance_and_mod9_stall_barrier",
            "dyadic_window_243x_compressed_steeper_slope_exponential_occupancy",
            "dyadic_window_sub500_3bit_collision_steeper_slope_exponential_occupancy",
        )
        for thm in w17_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(
            ax_map["cousin_diamond14_counter_model_separation"],
            [],
            "Expected [] axioms on cousin_diamond14_counter_model_separation",
        )
        for cf_thm in (
            "preimage_weight_square_preserves_superharmonicity",
            "cousin_diamond14_q6_noninteger_avoids_cone15",
            "ternary_carry_deficit_invariance_and_mod9_stall_barrier",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[cf_thm],
                f"Expected choice-free proof on {cf_thm}: {ax_map[cf_thm]}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 17 Lean modules
        for w17_mod in ("Wave17WholeSpaceCore.lean", "Wave17WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w17_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w17_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w17_mod}: {import_lines}",
            )

        w17_src = (
            (pkg_dir / "CollatzFormal/Wave17WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave17WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w17_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w17_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w17_src)
        self.assertEqual(len(doc_matches), 20)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave17WholeSpaceCore.lean",
            "CollatzFormal/Wave17WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w17_src)

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave17_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 17 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond14=True, D=True", out)
        self.assertLess(
            out.index("[Wave 16 Whole-Space Proof Loop]"),
            out.index("[Wave 17 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 17 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w17 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 138,
            "witness_bank_falsified_count": 60,
            "witness_bank_ground_truth_verified": True,
            "front_a_bidirectional_b_t_and_dp2_20cycle_all_m": {
                "c39_c78_b_subdiag_cascade_collapse_verified": True,
                "simultaneous_bidirectional_b_and_t_cones_farkas_verified": False,
                "dp2_no_1_20_cycles_and_all_m_block_locks_verified": True,
            },
            "front_b_rect_dominance_12x12_t4u3_and_6block_brox": {
                "rect_coprime_exact_product_and_factorial_dominance_verified": True,
                "laurent_12x12_t4u3_cone_flip_and_exact_u1_zero_locus_verified": False,
                "all_rotation_cyclic_brox_and_multiprime_6block_verified": True,
            },
            "front_c_four_var_runs_2gram_exp_and_diamond14": {
                "four_var_runs_and_2gram_syzygies_verified": False,
                "cousin_diamond14_outside_cones4to15_descent_verified": True,
                "cousin_diamond14_cone15_12tier_cascade_verified": False,
                "cousin_diamond14_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond14_countermodels_verified": True,
            },
            "front_d_markov_mod118098_and_243x_steeper_exponential_occupancy": {
                "markov_mod118098_and_mod1024_prefix54_lift_verified": False,
                "compressed_243x_steeper_slope_exponential_occupancy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave17_whole_space_campaign",
            return_value=failed_w17,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond14=False, D=False", buf_fail.getvalue())


class TestWave18WholeSpaceCampaign(unittest.TestCase):
    """Wave 18 whole-space red-team, Lean 4 kernel, edge-case, and CLI gate tests."""

    def test_wave18_exports_witness_bank_and_campaign(self) -> None:
        import collatz_analysis
        from collatz_analysis import (
            audit_w18_front_a_dual_bt_3d_block_nilp_and_dp2_25cycle_infinite_m,
            audit_w18_front_b_rect_general_u_lcm_12x12_multiu_and_all_m_brox,
            audit_w18_front_c_complete_3gram_debruijn_exp_and_diamond15,
            audit_w18_front_d_markov_mod354294_and_sub250_slope5_exponential_occupancy,
            binary_three_grams,
            choose_bottom_4bit_collision_531441,
            choose_four_step_ternary_carry_243,
            cousin_diamond15_block_return,
            cousin_diamond15_step_int,
            cousin_diamond15_step_q6,
            generate_full_proof_suite_report,
            is_diamond15_cone16,
            load_witness_bank,
            run_wave18_whole_space_campaign,
            verify_witness_bank_ground_truth,
        )

        w18_exports = (
            "audit_w18_front_a_dual_bt_3d_block_nilp_and_dp2_25cycle_infinite_m",
            "audit_w18_front_b_rect_general_u_lcm_12x12_multiu_and_all_m_brox",
            "audit_w18_front_c_complete_3gram_debruijn_exp_and_diamond15",
            "audit_w18_front_d_markov_mod354294_and_sub250_slope5_exponential_occupancy",
            "binary_three_grams",
            "choose_bottom_4bit_collision_531441",
            "choose_four_step_ternary_carry_243",
            "cousin_diamond15_block_return",
            "cousin_diamond15_step_int",
            "cousin_diamond15_step_q6",
            "is_diamond15_cone16",
            "run_wave18_whole_space_campaign",
        )
        for sym in w18_exports:
            self.assertIn(sym, collatz_analysis.__all__)
            self.assertTrue(callable(getattr(collatz_analysis, sym)))

        bank = load_witness_bank()
        self.assertGreaterEqual(len(bank["domains"]["z_pos_high_glide"]), 64)
        self.assertGreaterEqual(len(bank["domains"]["m1_q2_pos"]), 34)
        self.assertGreaterEqual(len(bank["domains"]["m2_z_neg"]), 4)
        self.assertGreaterEqual(len(bank["domains"]["m3_supercritical"]), 18)
        self.assertGreaterEqual(len(bank["domains"]["log2_3_convergents"]), 27)
        total_wits = sum(len(v) for v in bank["domains"].values())
        self.assertGreaterEqual(total_wits, 147)
        self.assertGreaterEqual(len(bank["falsified_hypotheses"]), 64)

        hyp_ids = {h["hypothesis_id"] for h in bank["falsified_hypotheses"]}
        for hid in (
            "W18_H1_DUAL_B_TOPROW_T_SUBDIAG_AND_3D_BLOCK_NILPOTENT_CONES_AND_OMEGA12_DIAMOND15_BARRIER",
            "W18_H2_UNREDUCED_ODD_U_RECT_PRODUCT_12X12_U2_CONE_POSITIVITY_AND_FIVE_PIVOT_7BLOCK_BROX",
            "W18_H3_COMPLETE_3GRAM_AND_FIVE_VAR_DEBRUIJN_EXP_PREIMAGE_WEIGHTS",
            "W18_H4_LEN10_PREFIX_WEIGHT12_EXHAUSTION_AND_MOD81_SPAN14_STALL",
        ):
            self.assertIn(hid, hyp_ids)

        truth = verify_witness_bank_ground_truth()
        self.assertTrue(truth["all_witnesses_ground_truth_verified"])
        self.assertGreaterEqual(truth["verified_witness_count"], 147)
        self.assertEqual(truth["failed_witness_ids"], ())

        w18 = run_wave18_whole_space_campaign()
        self.assertTrue(w18["passed"])
        self.assertEqual(w18["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w18["universality_gate_passed"])
        self.assertGreaterEqual(w18["witness_bank_total_entries"], 147)
        self.assertGreaterEqual(w18["witness_bank_falsified_count"], 64)

        fa = audit_w18_front_a_dual_bt_3d_block_nilp_and_dp2_25cycle_infinite_m()
        self.assertTrue(fa["c39_c78_dual_bt_cascade_and_3d_block_nilp_gt_verified"])
        self.assertTrue(fa["simultaneous_3d_block_nilpotent_cones_farkas_verified"])
        self.assertTrue(fa["dp2_no_1_25_cycles_and_infinite_m_block_exclusions_verified"])

        fb = audit_w18_front_b_rect_general_u_lcm_12x12_multiu_and_all_m_brox()
        self.assertTrue(fb["rect_general_u_coprime_iff_and_primitive_lcm_verified"])
        self.assertTrue(fb["laurent_12x12_t4u3_u2_to_5_nonvanishing_and_2adic_congr_verified"])
        self.assertTrue(fb["all_m_parametric_brox_and_7block_elimination_verified"])

        fc = audit_w18_front_c_complete_3gram_debruijn_exp_and_diamond15()
        self.assertTrue(fc["three_gram_debruijn_syzygies_and_4_cardinal_families_verified"])
        self.assertTrue(fc["cousin_diamond15_outside_cones4to16_descent_verified"])
        self.assertTrue(fc["cousin_diamond15_cone16_13tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond15_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond15_countermodels_verified"])

        fd = audit_w18_front_d_markov_mod354294_and_sub250_slope5_exponential_occupancy()
        self.assertTrue(fd["markov_mod354294_and_mod2048_prefix108_lift_verified"])
        self.assertTrue(fd["all54_len10_escapes_verified"])
        self.assertTrue(fd["mod81_span14_stall_verified"])
        self.assertTrue(fd["sub250_4bit_collision_slope5_exponential_occupancy_verified"])
        self.assertLessEqual(fd["sub250_min_m0"], 250)
        self.assertEqual(fd["sub250_min_m0"], 210)
        self.assertLessEqual(fd["sub250_slope_c"], 5)
        self.assertEqual(fd["sub250_slope_c"], 5)

        # Sanity-check imported callables directly
        self.assertEqual(binary_three_grams(3), (0, 0, 0, 0, 0, 0, 0, 0))
        self.assertEqual(binary_three_grams(4), (0, 0, 0, 0, 1, 0, 0, 0))
        self.assertTrue(is_diamond15_cone16(54_043_172_876_472_461))
        self.assertEqual(cousin_diamond15_step_int(54_043_172_876_472_461), 20_266_189_828_677_173)
        self.assertEqual(cousin_diamond15_block_return(54_043_172_876_472_461), (30, 1))
        self.assertEqual(cousin_diamond15_step_q6(1), 2)
        self.assertEqual(len(choose_four_step_ternary_carry_243(1, 0, 0)), 4)
        self.assertEqual(len(choose_bottom_4bit_collision_531441(0)), 4)

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave18_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave18_whole_space_campaign"]["passed"])

    def test_wave18_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import math
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_balanced_7block_five_pivot_ub_lt_3d,
            _dynamic_pred_c39_w17_farkas_covers_3d_block_nilp_cones,
            _dynamic_pred_laurent_12x12_u_ge2_cone_pos_or_odd_u3_unreduced_coprime,
            _dynamic_pred_len10_prefix_forces_weight12,
            _dynamic_pred_m1_no_one_block_21_to_25_odd_step_cycles,
            _dynamic_pred_phi2_on_cousin_diamond15_outside_cones4to15,
            _dynamic_pred_three_gram_and_5var_debruijn_preimage_weight,
            binary_alt_transitions,
            binary_one_runs,
            binary_three_grams,
            binary_two_grams,
            choose_bottom_4bit_collision_531441,
            choose_four_step_ternary_carry_243,
            cousin_diamond2_phi,
            cousin_diamond14_step_q6,
            cousin_diamond15_block_return,
            cousin_diamond15_step_int,
            cousin_diamond15_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond14_cone15,
            is_diamond15_cone16,
            laurent_twobase_12x12_t4u3_det_matrix,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # 1. Binary 3-gram De Bruijn vertex-flow syzygies, boundary cases (0..129), & error paths
        for small_n in (0, 1, 2, 3):
            self.assertEqual(binary_three_grams(small_n), (0, 0, 0, 0, 0, 0, 0, 0))
        self.assertEqual(binary_three_grams(4), (0, 0, 0, 0, 1, 0, 0, 0))
        self.assertEqual(binary_three_grams(5), (0, 0, 0, 0, 0, 1, 0, 0))
        self.assertEqual(binary_three_grams(6), (0, 0, 0, 0, 0, 0, 1, 0))
        self.assertEqual(binary_three_grams(7), (0, 0, 0, 0, 0, 0, 0, 1))
        for n_chk in range(4, 130):
            l_c = n_chk.bit_length()
            p_c = n_chk.bit_count()
            t_c = binary_alt_transitions(n_chk)
            c00, c01, _, c11 = binary_two_grams(n_chk)
            g000, g001, g010, g011, g100, g101, g110, g111 = binary_three_grams(n_chk)
            r4 = n_chk & 3
            b0 = n_chk & 1
            s2 = (n_chk >> (l_c - 2)) & 1
            i0 = 1 if r4 == 0 else 0
            i1 = 1 if r4 == 1 else 0
            i3 = 1 if r4 == 3 else 0
            self.assertEqual(g000 + g001 + g010 + g011 + g100 + g101 + g110 + g111 + 2, l_c)
            self.assertEqual(g100, g001 + i0)
            self.assertEqual(g001 + g101, c01)
            self.assertEqual(g000 + g001 + i0, c00)
            self.assertEqual(g011 + g111 + s2, c11)
            self.assertEqual(g110 + g111 + i3, c11)
            self.assertEqual(g010 + g011 + i1, c01)
            e000 = b0 + 2 - 2 * i0
            e100 = 2 * i0
            e101 = b0
            e011 = (1 - b0) + 2 - 2 * s2
            e110 = (1 - b0) + 2 - 2 * i3
            e010 = 2 * b0 + 2 * s2 - 2 * i1
            self.assertLessEqual(e000, 3)
            self.assertLessEqual(e100, 2)
            self.assertLessEqual(e101, 1)
            self.assertLessEqual(e011, 3)
            self.assertLessEqual(e110, 3)
            self.assertLessEqual(e010, 4)
            self.assertEqual(2 * g000 + (2 * p_c + t_c + 2 * g001 + 3), 2 * l_c + e000)
            self.assertEqual(2 * g100, 2 * g001 + e100)
            self.assertEqual(2 * g101 + (2 * g001 + 1), t_c + e101)
            self.assertEqual(2 * g011 + (t_c + 2 * g111 + 4), 2 * p_c + e011)
            self.assertEqual(2 * g110 + (t_c + 2 * g111 + 4), 2 * p_c + e110)
            self.assertEqual(2 * g010 + 2 * p_c, 2 * t_c + 2 * g111 + e010)
        # Verify pure 3-gram separation on 535 -> 803 (identical L, P, T, R_1 and 2-grams, distinct 3-grams)
        self.assertEqual(
            (535 .bit_length(), 535 .bit_count(), binary_alt_transitions(535), binary_one_runs(535)),
            (803 .bit_length(), 803 .bit_count(), binary_alt_transitions(803), binary_one_runs(803)),
        )
        self.assertEqual(binary_two_grams(535), binary_two_grams(803))
        self.assertNotEqual(binary_three_grams(535), binary_three_grams(803))
        for bad_n in (-1, -5, True, False, 1.5, "4"):
            with self.assertRaises(ValueError):
                binary_three_grams(bad_n)  # type: ignore[arg-type]

        # 2. Exhaustive spec & error-path checks on choose_four_step_ternary_carry_243 & choose_bottom_4bit_collision_531441
        for r243 in [v for v in range(243) if v % 3 != 0]:
            for e162 in (0, 1, 53, 81, 161):
                quads_16 = [choose_four_step_ternary_carry_243(r243, e162, fb) for fb in range(16)]
                self.assertEqual(len(set(quads_16)), 16)
                for s1, s2, s3, s4 in quads_16:
                    self.assertTrue(all(si >= 1 for si in (s1, s2, s3, s4)))
                    self.assertGreaterEqual(s1 + s2 + s3 + s4, 8)
                    self.assertLessEqual(s1 + s2 + s3 + s4, 18)
                    e1_m = (e162 - s1) % 162
                    d1_m = (r243 - pow(2, e1_m, 243)) % 243
                    self.assertEqual(d1_m % 3, 0)
                    r1_81 = (d1_m // 3) % 81
                    self.assertNotEqual(r1_81 % 3, 0)
                    e2_m = (e1_m - s2) % 54
                    d2_m = (r1_81 - pow(2, e2_m, 81)) % 81
                    self.assertEqual(d2_m % 3, 0)
                    r2_27 = (d2_m // 3) % 27
                    self.assertNotEqual(r2_27 % 3, 0)
                    e3_m = (e2_m - s3) % 18
                    d3_m = (r2_27 - pow(2, e3_m, 27)) % 27
                    self.assertEqual(d3_m % 3, 0)
                    r3_9 = (d3_m // 3) % 9
                    self.assertNotEqual(r3_9 % 3, 0)
                    e4_m = (e3_m - s4) % 6
                    self.assertIn((r3_9 - pow(2, e4_m, 9)) % 9, (3, 6))
        for bad_r243 in (-1, 0, 3, 9, 81, 243, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_four_step_ternary_carry_243(bad_r243, 0, 0)  # type: ignore[arg-type]
        for bad_e162 in (-1, 162, True, False, 1.5):
            with self.assertRaises(ValueError):
                choose_four_step_ternary_carry_243(1, bad_e162, 0)  # type: ignore[arg-type]
        for bad_fb in (-1, 16, True, False, "0"):
            with self.assertRaises(ValueError):
                choose_four_step_ternary_carry_243(1, 0, bad_fb)  # type: ignore[arg-type]

        for k_chk in (0, 1, 80, 81, 162, 354_293):
            e4_b, e3_b, e2_b, e1_b = choose_bottom_4bit_collision_531441(k_chk)
            self.assertGreaterEqual(e4_b, 9)
            self.assertLess(e4_b, e3_b)
            self.assertLess(e3_b, e2_b)
            self.assertLess(e2_b, e1_b)
            self.assertLessEqual(e1_b, 181)
            self.assertEqual(
                (
                    pow(2, e1_b, 531_441)
                    + 3 * pow(2, e2_b, 531_441)
                    + 9 * pow(2, e3_b, 531_441)
                    + 27 * pow(2, e4_b, 531_441)
                )
                % 531_441,
                pow(2, k_chk, 531_441),
            )
        for bad_k531 in (-1, 354_294, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_bottom_4bit_collision_531441(bad_k531)  # type: ignore[arg-type]

        # 3. Boundary & 13-tier /8 cascade checks for T_diamond15 and Cone 16
        self.assertFalse(is_diamond15_cone16(18_014_375_857_508_493))
        self.assertFalse(is_diamond15_cone16(54_043_172_876_472_460))
        self.assertTrue(is_diamond15_cone16(54_043_172_876_472_461))  # 2^54 * 3 - 22651973491 (minimal Cone 16)
        self.assertFalse(is_diamond15_cone16((1 << 54) * 15 - 22_651_973_491))  # coprime23 == 5 != 1
        self.assertFalse(is_diamond15_cone16((1 << 54) * 5 - 22_651_973_491))  # x % 3 == 0 != 2
        y_c15 = cousin_diamond15_step_int(54_043_172_876_472_461)
        self.assertEqual(y_c15, 20_266_189_828_677_173)
        self.assertTrue(is_diamond14_cone15(y_c15))
        self.assertGreater(cousin_diamond2_phi(y_c15), cousin_diamond2_phi(54_043_172_876_472_461))
        self.assertEqual(cousin_diamond15_step_int(20_266_189_828_677_173), 1_899_955_296_438_485)
        self.assertEqual(cousin_diamond15_block_return(54_043_172_876_472_461), (30, 1))
        self.assertEqual(cousin_diamond15_block_return(108_086_368_404_918_413), (26, 1))
        self.assertEqual(cousin_diamond15_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond15_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond15_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond15_step_int(-1), -1)
        self.assertEqual(cousin_diamond15_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond15_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        # Non-integer Q_(6)^+ rationals ALWAYS bypass Cone 16
        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond15_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (
                1,
                19,
                54_043_172_876_472_461,
                108_086_368_404_918_413,
                54_043_172_876_472_461 * den + 2,
            ):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(
                        cousin_diamond15_step_q6(f_q6),
                        cousin_diamond14_step_q6(f_q6),
                    )
        for n_int in (1, 2, 3, 27, 54_043_172_876_472_461, 108_086_368_404_918_413):
            self.assertEqual(
                cousin_diamond15_step_q6(Fraction(n_int, 1)),
                Fraction(cousin_diamond15_step_int(n_int), 1),
            )

        # Error-path validation across T_diamond15 primitives (including strict bool rejection)
        for bad_x in (True, False, 2.5, "54043172876472461"):
            with self.assertRaises(ValueError):
                is_diamond15_cone16(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond15_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond15_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond15_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond15_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond15_step_q6(bad_frac)

        # 4. Synthetic witness-bank check across ALL 7 Wave 18 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            # s=2 on F_neg111: n_s = 653 * (1024^2 - 1) // 1023 = 669325, Wait: use pure 3-gram s=535*4^3+... or 535 -> 803:
            # Find another pure 3-gram invariant step (535*64+21 = 34261 -> (3*34261+1)//2 = 51392? Let's check:
            # 1303 * (2048^2 - 1) // 2047? No, let's check (535 << 4) + ...: in binary, 535 = 1000010111_2 -> 803 = 1100100011_2!
            # Appending '01' x 2? Better: 10000010111_2 = 1047 -> (3*1047+1)//2 = 1571 = 11000100011_2!
            # Check 1047 (10000010111, L=11, c00=4, c01=2, c10=2, c11=2, c000=3, c001=1, c111=1)
            # vs 1571 (11000100011, L=11, c00=4, c01=2, c10=2, c11=2, c000=2, c001=2, c111=0) — 1571 % 3 == 2!
            self.assertEqual(binary_two_grams(1047), binary_two_grams(1571))
            self.assertEqual(1571 % 3, 2)
            self.assertEqual((3 * 1047 + 1) // 2, 1571)
            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_C39_3D_NILP_K9_ESCAPE",
                    "seed": 4919,
                    "c39_3d_block_nilp_topleft_val": 9,
                    "c39_3d_block_nilp_strict_rules": 37,
                    "c78_3d_block_nilp_strict_rules": 74,
                    "c39_dual_bt_d2_strict_rules": 26,
                    "c39_w17_row1_farkas_max_pos_excess": 10,
                    "c39_w17_row2_farkas_max_pos_excess": 10,
                    "c39_forced_t_unit_topleft_count": 12,
                    "c78_forced_t_unit_topleft_count": 24,
                    "kills_mechanisms": ["c39_3d_nilp"],
                },
                {
                    "witness_id": "SYNTH_3GRAM_PURE_1047_TO_1571",
                    "seed": 1047,
                    "next_compressed": 1571,
                    "preimage_3gram_even_sibling": 3142,
                    "kills_mechanisms": ["3gram_debruijn"],
                },
                {
                    "witness_id": "SYNTH_D15_CONE16_K60_M1",
                    "seed": 3 * (1 << 60) - 22_651_973_491,
                    "cousin_diamond15_next": (9 * (1 << 60) - 3 * 22_651_973_491 + 1) // 8,
                    "kills_mechanisms": ["phi2_on_diamond15"],
                },
                {
                    "witness_id": "SYNTH_ALLONES10_LEN22_W11",
                    "core_word": [1] * 10 + [0] * 11 + [1],
                    "q_index": 0,
                    "allones10_prefix_weight10": 10,
                    "kills_mechanisms": ["allones10_w12"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_M1_23STEP_ONE_BLOCK_CYCLE",
                    "numerator": (3**23) - (2**23),
                    "denominator": (2**37) - (3**23),
                    "period_k": 37,
                    "weight_w": 23,
                    "m_blocks": 1,
                    "parity_vector": [1] * 23 + [0] * 14,
                    "kills_mechanisms": ["m1_23cyc"],
                },
                {
                    "witness_id": "SYNTH_BALANCED_7BLOCK_34_2X6_128",
                    "balanced_7block_params": [[34, 2]] * 6 + [[34, 128]],
                    "kills_mechanisms": ["bal7_brox"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_LAURENT_12X12_T4U3_5_8_U5_SYNTH",
                    "W": 5,
                    "K": 8,
                    "laurent_12x12_t4u3_5_8_u2_det": laurent_twobase_12x12_t4u3_det_matrix(5, 8, 2),
                    "laurent_12x12_t4u3_5_8_u5_det": laurent_twobase_12x12_t4u3_det_matrix(5, 8, 5),
                    "rect_12x12_t3u4_5_8_u3_gcd": 343,
                    "kills_mechanisms": ["laur12_u5"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w18.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthC39Nilp3D", _dynamic_pred_c39_w17_farkas_covers_3d_block_nilp_cones,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_C39_3D_NILP_K9_ESCAPE"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "Synth3Gram", _dynamic_pred_three_gram_and_5var_debruijn_preimage_weight,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_3GRAM_PURE_1047_TO_1571"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD15", _dynamic_pred_phi2_on_cousin_diamond15_outside_cones4to15,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D15_CONE16_K60_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthAllOnes10W12", _dynamic_pred_len10_prefix_forces_weight12,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_ALLONES10_LEN22_W11"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthM123Cyc", _dynamic_pred_m1_no_one_block_21_to_25_odd_step_cycles,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_M1_23STEP_ONE_BLOCK_CYCLE"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthBal7Brox", _dynamic_pred_balanced_7block_five_pivot_ub_lt_3d,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("m1_q2_pos", "SYNTH_BALANCED_7BLOCK_34_2X6_128"))
            g7 = evaluate_hypothesis_against_witness_bank(
                "SynthLaur12U5", _dynamic_pred_laurent_12x12_u_ge2_cone_pos_or_odd_u3_unreduced_coprime,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g7["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_12X12_T4U3_5_8_U5_SYNTH"))

            # 5. Verify primary ground-truth corruption detection across ALL 9 new Wave 18 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_3D_BLOCK_NILP_AND_DUAL_BT_ESCAPE", "c39_3d_block_nilp_strict_rules", 36),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_3GRAM_PURE_535_TO_803", "preimage_3gram_even_sibling", 1604),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND15_CONE16_54043172876472461_JUMP", "cousin_diamond15_steps_to_1", 29),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES10_WEIGHT11_PREFIX_ESCAPE", "allones10_escape_parity_weight", 12),
                ("m1_q2_pos", "M1_DP2_22CYCLE_31376865305_OVER_2978678759", "weight_w", 21),
                ("m1_q2_pos", "M1_BALANCED_7BLOCK_FIVE_PIVOT_ESCAPE", "balanced_7block_h0", 999),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND15_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND15_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_12X12_T4U3_5_8_U5_FLIP_AND_RECT_ODD_U3_OVERLAP", "rect_12x12_t3u4_5_8_u3_gcd", 49),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w18_all9.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # 6. Verify subtle secondary-field corruptions on Wave 18 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_3D_BLOCK_NILP_AND_DUAL_BT_ESCAPE", "c78_forced_t_unit_topleft_count", 23),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_3GRAM_PURE_535_TO_803", "preimage_3gram_target", [1, 1, 1, 1, 1, 1, 1, 1]),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND15_CONE16_54043172876472461_JUMP", "cousin_diamond15_next", 20_266_189_828_677_171),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES10_WEIGHT11_PREFIX_ESCAPE", "allones10_prefix_weight10", 9),
                ("m1_q2_pos", "M1_BALANCED_7BLOCK_FIVE_PIVOT_ESCAPE", "balanced_7block_six_pivot_ub", 123),
                ("log2_3_convergents", "LAURENT_12X12_T4U3_5_8_U5_FLIP_AND_RECT_ODD_U3_OVERLAP", "rect_12x12_t3u4_5_8_u3_quot_mod_row", 0),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w18_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # 7. Verify bool-masquerading-as-int and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_C39_3D_BLOCK_NILP_AND_DUAL_BT_ESCAPE",
                    {"c39_3d_block_nilp_topleft_val": True},
                    (),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_PREIMAGE_3GRAM_PURE_535_TO_803",
                    {"preimage_3gram_even_sibling": False},
                    (),
                ),
                (
                    "m1_q2_pos",
                    "M1_BALANCED_7BLOCK_FIVE_PIVOT_ESCAPE",
                    {},
                    ("balanced_7block_six_pivot_ub",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_ALLONES10_WEIGHT11_PREFIX_ESCAPE",
                    {},
                    ("allones10_escape_parity_weight",),
                ),
                (
                    "log2_3_convergents",
                    "LAURENT_12X12_T4U3_5_8_U5_FLIP_AND_RECT_ODD_U3_OVERLAP",
                    {"rect_12x12_t3u4_5_8_u3_prim_lcm_divides": 1},
                    (),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w18_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # 8. Verify boundary/malformed-type corruptions return False cleanly without uncaught exceptions
            boundary_batches = (
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES10_WEIGHT11_PREFIX_ESCAPE", {"core_word": []}),
                    ("z_pos_high_glide", "ZPOS_PREIMAGE_3GRAM_PURE_535_TO_803", {"seed": "535"}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND15_1_OVER_7", {"denominator": 0}),
                    ("m1_q2_pos", "M1_BALANCED_7BLOCK_FIVE_PIVOT_ESCAPE", {"x0": 17}),
                    ("log2_3_convergents", "LAURENT_12X12_T4U3_5_8_U5_FLIP_AND_RECT_ODD_U3_OVERLAP", {"K": -1}),
                ],
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES10_WEIGHT11_PREFIX_ESCAPE", {"q_index": -1}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND15_1_OVER_7", {"x0": "1/3", "numerator": 1, "denominator": 3}),
                    ("m1_q2_pos", "M1_DP2_22CYCLE_31376865305_OVER_2978678759", {"parity_vector": "bad"}),
                    ("m3_supercritical", "M3_COUSIN_DIAMOND15_7X1_CYCLE5", {"multiplier_q": 2}),
                ],
                [
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND15_1_OVER_7", {"orbit": ["1/0"]}),
                    (
                        "m1_q2_pos",
                        "M1_BALANCED_7BLOCK_FIVE_PIVOT_ESCAPE",
                        {"balanced_7block_params": [[17, True]] + [[17, 2]] * 5 + [[17, 58]]},
                    ),
                ],
            )
            for idx_bc, batch_bc in enumerate(boundary_batches):
                bad_bc = copy.deepcopy(base_bank)
                for dom, wid, updates in batch_bc:
                    for item in bad_bc["domains"][dom]:
                        if item["witness_id"] == wid:
                            item.update(updates)
                bad_p_bc = Path(tmpdir) / f"corrupt_w18_boundary_{idx_bc}.json"
                bad_p_bc.write_text(json.dumps(bad_bc), encoding="utf-8")
                chk_bc = verify_witness_bank_ground_truth(bad_p_bc)
                self.assertFalse(chk_bc["all_witnesses_ground_truth_verified"])
                for _, wid, updates in batch_bc:
                    self.assertIn(wid, chk_bc["failed_witness_ids"], f"Missing failed ID {wid} on {updates}")

            # 9. Dynamic predicate positive checks
            self.assertTrue(
                _dynamic_pred_len10_prefix_forces_weight12(
                    "z_pos_high_glide",
                    {"core_word": [1] * 12, "q_index": 0, "allones10_prefix_weight10": 10},
                )
            )
            self.assertTrue(
                _dynamic_pred_balanced_7block_five_pivot_ub_lt_3d(
                    "m1_q2_pos",
                    {"balanced_7block_params": [[17, 2]] * 6 + [[17, 10]]},
                )
            )

        # 10. Concrete BigInt leaf check at sub-250 M = 215 <= 250 (B = 1) and M = 230 <= 250 (B = 4, 16 leaves!)
        for b_bits, m_low in ((1, 215), (4, 230)):
            self.assertLessEqual(m_low, 250)
            self.assertEqual(m_low, 210 + 5 * b_bits)
            k4 = (b_bits + 3) // 4
            w_low = 4 * k4 + 11
            b0_low = (3**w_low).bit_length()
            delta3_low = next(d_v for d_v in (3, 4, 5, 6) if ((b0_low + 1 + d_v) % 6) in (2, 4))
            a_low = b0_low + delta3_low
            q3_low = ((1 << (a_low + 1)) - 1) // 3
            l_low = m_low - delta3_low
            leaves_w18 = set()
            for mask_low in range(1 << b_bits):
                cur_mod = 3 ** (4 * k4 + 12)
                e_cur = l_low - 1
                r_cur = (q3_low * pow(2, e_cur, cur_mod)) % cur_mod
                s1_l, s2_l, s3_l, s4_l = choose_four_step_ternary_carry_243(
                    r_cur % 243, e_cur % 162, mask_low & 15
                )
                top_pos = []
                for s_st in (s1_l, s2_l, s3_l, s4_l):
                    e_cur -= s_st
                    r_cur = ((r_cur - pow(2, e_cur, cur_mod)) % cur_mod) // 3
                    cur_mod //= 3
                    top_pos.append(e_cur)
                self.assertEqual(cur_mod, 3**12)
                rhs12_l = (r_cur - (81 * 1085 + 7 * (3**10))) % (3**12)
                k_dl_l = 0 if (rhs12_l % 3) == 1 else 1
                ord_l, mod_l = 2, 3
                for _ in range(1, 12):
                    mod_nl = mod_l * 3
                    for dg_l in (0, 1, 2):
                        if pow(2, k_dl_l + dg_l * ord_l, mod_nl) == (rhs12_l % mod_nl):
                            k_dl_l += dg_l * ord_l
                            break
                    ord_l, mod_l = ord_l * 3, mod_nl
                eb4, eb3, eb2, eb1 = choose_bottom_4bit_collision_531441(k_dl_l)
                self.assertLessEqual(eb1 + 1, e_cur)
                c_low = (
                    (3**9) * 1085
                    + (3**8) * (1 << eb4)
                    + (3**7) * (1 << eb3)
                    + (3**6) * (1 << eb2)
                    + (3**5) * (1 << eb1)
                    + (3**4) * (1 << top_pos[3])
                    + (3**3) * (1 << top_pos[2])
                    + (3**2) * (1 << top_pos[1])
                    + 3 * (1 << top_pos[0])
                    + (1 << (l_low - 1))
                )
                num_low = (1 << (l_low + a_low)) - c_low
                self.assertEqual(num_low % (3**w_low), 0)
                y_low = num_low // (3**w_low)
                self.assertGreaterEqual(y_low, 1 << m_low)
                self.assertLess(y_low, 1 << (m_low + 1))
                self.assertEqual(y_low % 512, 507)
                self.assertEqual(y_low % 9, 7)
                leaves_w18.add(y_low)
            self.assertEqual(len(leaves_w18), 1 << b_bits)
        self.assertEqual(math.gcd((1 << 65) - (3**41), 7), 1)
        self.assertEqual((pow((3**6) * 7, -1, 1 << 6) * 7), 105)

        # 11. Regression checks on true all-m family [(17, 2)^(m - 1), (17, 8*m + 2)] (vs invalid 6*m + 16 at m >= 8),
        #     d_a = 3, d_mult = 7 family [(11, 3)^(m - 1), (11, 6*m + 3)], and 12x12 (2, 3)-adic / K=4W uniqueness:
        self.assertLess((1 << (25 * 8 + 14)) - (3 ** (17 * 8)), 0)
        for m_chk in range(2, 20):
            d_17 = (1 << (27 * m_chk)) - (3 ** (17 * m_chk))
            self.assertGreater(d_17, 0)
            if m_chk <= 17:
                self.assertGreater(2 * (3 ** (17 * m_chk)), 1 << (27 * m_chk))
            ub_17 = 6 * (3 ** ((m_chk - 1) * 17)) + (1 << ((m_chk - 2) * 19)) * (3**17) * (
                (1 << (8 * m_chk + 4)) - 1
            )
            self.assertLess(15 * ub_17, 3 * d_17)
            if (m_chk % 6) != 0:
                d_11 = (1 << (20 * m_chk)) - (3 ** (11 * m_chk))
                self.assertEqual(math.gcd(7, d_11), 1)
                ub_11 = 14 * (3 ** ((m_chk - 1) * 11)) + (1 << ((m_chk - 2) * 14)) * (3**11) * (
                    (1 << (6 * m_chk + 6)) - 1
                )
                self.assertLess(ub_11, 7 * d_11)
        for u_ray in range(1, 10):
            d_ray = laurent_twobase_12x12_t4u3_det_matrix(1, 4, u_ray)
            self.assertEqual(d_ray == 0, u_ray == 1)

    def test_wave18_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 75)
        self.assertGreaterEqual(res["theorems_audited"], 2495)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 624)
        self.assertTrue(any(Path(p).name == "Wave18WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave18WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w18_theorems = (
            "twosided_c39_c78_dual_b_toprow_and_t_subdiag_impossibility",
            "simultaneous_d3_block_nilpotent_btr_farkas_locks",
            "leftAnchoredDP2_no_1_to_25_cycles_and_infinite_m_block_exclusions",
            "laurent_rect_general_u_coprime_iff_and_primitive_lcm_law",
            "laurent_12x12_t4u3_u2_to_5_nonvanishing_and_2adic_zero_horizon",
            "m_block_all_m_parametric_pivot_brox_and_7block_elimination",
            "binary_three_gram_debruijn_syzygies",
            "eventual_five_var_and_complete_3gram_exp_impossibility",
            "cousin_diamond15_q6_noninteger_avoids_cone16",
            "cousin_diamond15_hensel_inv_and_nat_int_q6_agreement",
            "cousin_diamond15_outside_cones4to16_descent_and_mod16_nonreentry",
            "cousin_diamond15_cones4to16_exact_return",
            "cousin_diamond15_global_convergence",
            "cousin_diamond15_thirteen_tier_cascade_and_laurent_impossibility",
            "cousin_diamond15_counter_model_separation",
            "markovShift_mod354294_bijection_and_mod2048_prefix108_lift",
            "mod81_span14_stall_and_mod243_four_step_macro_cert",
            "dyadic_window_sub250_4bit_collision_slope5_exponential_occupancy",
        )
        for thm in w18_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(
            ax_map["cousin_diamond15_counter_model_separation"],
            [],
            "Expected [] axioms on cousin_diamond15_counter_model_separation",
        )
        for cf_thm in (
            "binary_three_gram_debruijn_syzygies",
            "cousin_diamond15_q6_noninteger_avoids_cone16",
            "mod81_span14_stall_and_mod243_four_step_macro_cert",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[cf_thm],
                f"Expected choice-free proof on {cf_thm}: {ax_map[cf_thm]}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 18 Lean modules
        for w18_mod in ("Wave18WholeSpaceCore.lean", "Wave18WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w18_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w18_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w18_mod}: {import_lines}",
            )

        w18_src = (
            (pkg_dir / "CollatzFormal/Wave18WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave18WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w18_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w18_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w18_src)
        public_doc_matches = [m for m in doc_matches if not m[1].strip()]
        self.assertEqual(len(public_doc_matches), 18)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave18WholeSpaceCore.lean",
            "CollatzFormal/Wave18WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w18_src)

        # Verify all Wave-18 Lean declaration identifiers cited in docs/JSON actually exist in CollatzFormal/*.lean
        lean_decl_pat = re.compile(
            r"^(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_']+)",
            flags=re.M,
        )
        all_lean_decls = {
            m_d.group(1)
            for lf in (pkg_dir / "CollatzFormal").glob("*.lean")
            for m_d in lean_decl_pat.finditer(lf.read_text(encoding="utf-8"))
        }
        self.assertIn("dualBTRSubMat2DC39", all_lean_decls)
        self.assertIn("laurentTrop3Mat12", all_lean_decls)
        for doc_rel in ("PROOF_SPACE_LEDGER.md", "MATHEMATICAL_FINDINGS.md", "README.md", "witness_bank.json"):
            doc_t = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for tick in set(re.findall(r"`([A-Za-z_][A-Za-z0-9_']*)`", doc_t)):
                if any(
                    kw in tick
                    for kw in ("Mat2DC", "Mat3DC", "Mat12", "MatTower", "diamond15", "354294", "dualBT")
                ):
                    self.assertIn(tick, all_lean_decls, f"Dangling Lean identifier {tick!r} in {doc_rel}")

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave18_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 18 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond15=True, D=True", out)
        self.assertLess(
            out.index("[Wave 17 Whole-Space Proof Loop]"),
            out.index("[Wave 18 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 18 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w18 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 147,
            "witness_bank_falsified_count": 64,
            "witness_bank_ground_truth_verified": True,
            "front_a_dual_bt_3d_block_nilp_and_dp2_25cycle_infinite_m": {
                "c39_c78_dual_bt_cascade_and_3d_block_nilp_gt_verified": True,
                "simultaneous_3d_block_nilpotent_cones_farkas_verified": False,
                "dp2_no_1_25_cycles_and_infinite_m_block_exclusions_verified": True,
            },
            "front_b_rect_general_u_lcm_12x12_multiu_and_all_m_brox": {
                "rect_general_u_coprime_iff_and_primitive_lcm_verified": True,
                "laurent_12x12_t4u3_u2_to_5_nonvanishing_and_2adic_congr_verified": False,
                "all_m_parametric_brox_and_7block_elimination_verified": True,
            },
            "front_c_complete_3gram_debruijn_exp_and_diamond15": {
                "three_gram_debruijn_syzygies_and_4_cardinal_families_verified": False,
                "cousin_diamond15_outside_cones4to16_descent_verified": True,
                "cousin_diamond15_cone16_13tier_cascade_verified": False,
                "cousin_diamond15_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond15_countermodels_verified": True,
            },
            "front_d_markov_mod354294_and_sub250_slope5_exponential_occupancy": {
                "markov_mod354294_and_mod2048_prefix108_lift_verified": False,
                "all54_len10_escapes_verified": True,
                "mod81_span14_stall_verified": True,
                "sub250_4bit_collision_slope5_exponential_occupancy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave18_whole_space_campaign",
            return_value=failed_w18,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond15=False, D=False", buf_fail.getvalue())



class TestWave19WholeSpaceCampaign(unittest.TestCase):
    """End-to-end verification of Wave 19 whole-space proof campaign (Fronts A-D)."""

    def test_wave19_whole_space_campaign_and_package_exports(self) -> None:
        from collatz_analysis import (
            audit_w19_front_a_expanding_b_multichan_4d_and_dp2_30cycle_het_m,
            audit_w19_front_b_12x12_u9_resonant_16x16_t4u4_and_multispike_brox,
            audit_w19_front_c_complete_4gram_debruijn_exp_and_diamond16,
            audit_w19_front_d_markov_mod1062882_and_sub160_slope4_exponential_occupancy,
            binary_four_grams,
            choose_bottom_5bit_collision_1594323,
            choose_six_step_ternary_carry_2187,
            cousin_diamond16_block_return,
            cousin_diamond16_step_int,
            cousin_diamond16_step_q6,
            generate_full_proof_suite_report,
            is_diamond16_cone17,
            laurent_twobase_16x16_t4u4_det_matrix,
            run_wave19_whole_space_campaign,
        )

        w19 = run_wave19_whole_space_campaign()
        self.assertTrue(w19["passed"])
        self.assertEqual(w19["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w19["universality_gate_passed"])
        self.assertGreaterEqual(w19["witness_bank_total_entries"], 157)
        self.assertGreaterEqual(w19["witness_bank_falsified_count"], 68)
        self.assertTrue(w19["witness_bank_ground_truth_verified"])

        fa = audit_w19_front_a_expanding_b_multichan_4d_and_dp2_30cycle_het_m()
        self.assertTrue(fa["c39_c78_expanding_b_and_3d_4d_inv_gt_verified"])
        self.assertTrue(fa["simultaneous_3d_inv_and_4d_multichan_farkas_verified"])
        self.assertTrue(fa["dp2_no_1_30_cycles_and_het_m_block_exclusions_verified"])

        fb = audit_w19_front_b_12x12_u9_resonant_16x16_t4u4_and_multispike_brox()
        self.assertTrue(fb["laurent_12x12_t4u3_u6_to_9_and_resonant_mod243_verified"])
        self.assertTrue(fb["laurent_16x16_t4u4_cone_flip_and_u1_to_5_nonvanishing_verified"])
        self.assertTrue(fb["all_m_multispike_hensel_brox_and_8block_verified"])

        fc = audit_w19_front_c_complete_4gram_debruijn_exp_and_diamond16()
        self.assertTrue(fc["four_gram_debruijn_syzygies_and_8_periodic_families_verified"])
        self.assertTrue(fc["cousin_diamond16_outside_cones4to17_descent_verified"])
        self.assertTrue(fc["cousin_diamond16_cone17_14tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond16_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond16_countermodels_verified"])

        fd = audit_w19_front_d_markov_mod1062882_and_sub160_slope4_exponential_occupancy()
        self.assertTrue(fd["markov_mod1062882_and_mod4096_prefix216_lift_verified"])
        self.assertTrue(fd["all108_len11_escapes_verified"])
        self.assertTrue(fd["mod243_span16_and_mod729_span20_stalls_verified"])
        self.assertTrue(fd["sub160_5bit_collision_slope4_exponential_occupancy_verified"])
        self.assertLessEqual(fd["sub160_min_m0"], 160)
        self.assertEqual(fd["sub160_min_m0"], 159)
        self.assertLessEqual(fd["sub160_slope_c"], 4)
        self.assertEqual(fd["sub160_slope_c"], 4)

        # Sanity-check imported callables directly
        self.assertEqual(binary_four_grams(7), (0,) * 16)
        self.assertEqual(binary_four_grams(8), (0,) * 8 + (1,) + (0,) * 7)
        self.assertTrue(is_diamond16_cone17(27_670_115_868_943_276_853))
        self.assertEqual(cousin_diamond16_step_int(27_670_115_868_943_276_853), 2_594_073_362_713_432_205)
        self.assertEqual(cousin_diamond16_block_return(27_670_115_868_943_276_853), (31, 1))
        self.assertEqual(cousin_diamond16_step_q6(1), 2)
        self.assertLess(laurent_twobase_16x16_t4u4_det_matrix(3, 5, 1), 0)
        self.assertGreater(laurent_twobase_16x16_t4u4_det_matrix(4, 7, 1), 0)
        self.assertEqual(len(choose_six_step_ternary_carry_2187(1, 0, 0)), 6)
        self.assertEqual(len(choose_bottom_5bit_collision_1594323(0)), 5)

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave19_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave19_whole_space_campaign"]["passed"])

    def test_wave19_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import math
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_balanced_8block_six_pivot_or_het_nonhensel_brox,
            _dynamic_pred_c39_w18_farkas_covers_inv_3d_4d_cones,
            _dynamic_pred_four_gram_and_9var_debruijn_preimage_weight,
            _dynamic_pred_laurent_16x16_t4u4_u1_cone_positivity,
            _dynamic_pred_len11_prefix_forces_weight13_or_mod729_slope4,
            _dynamic_pred_m1_no_one_block_26_to_30_odd_step_cycles,
            _dynamic_pred_phi2_on_cousin_diamond16_outside_cones4to16,
            binary_alt_transitions,
            binary_four_grams,
            binary_three_grams,
            choose_bottom_5bit_collision_1594323,
            choose_six_step_ternary_carry_2187,
            cousin_diamond2_phi,
            cousin_diamond15_step_q6,
            cousin_diamond16_block_return,
            cousin_diamond16_step_int,
            cousin_diamond16_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond15_cone16,
            is_diamond16_cone17,
            laurent_twobase_12x12_t4u3_det_matrix,
            laurent_twobase_16x16_t4u4_det_matrix,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # 1. Binary 4-gram De Bruijn vertex-flow syzygies, boundary inputs (0..260), & error paths
        for small_n in range(8):
            self.assertEqual(binary_four_grams(small_n), (0,) * 16)
        for p8 in range(8, 16):
            expected_16 = tuple(1 if idx == p8 else 0 for idx in range(16))
            self.assertEqual(binary_four_grams(p8), expected_16)
        for n_chk in range(8, 265):
            l_c = n_chk.bit_length()
            g3 = binary_three_grams(n_chk)
            g4 = binary_four_grams(n_chk)
            r8 = n_chk & 7
            s2 = (n_chk >> (l_c - 2)) & 1
            s3 = (n_chk >> (l_c - 3)) & 1
            top3 = 4 + 2 * s2 + s3
            self.assertEqual(sum(g4) + 3, l_c)
            for v3 in range(8):
                self.assertEqual(g4[2 * v3] + g4[2 * v3 + 1] + (1 if r8 == v3 else 0), g3[v3])
                self.assertEqual(g4[v3] + g4[v3 + 8] + (1 if top3 == v3 else 0), g3[v3])
        # Pure 4-gram separations: 139 -> 209 (even 418) & Syracuse 1489 -> 1117
        self.assertEqual(
            (139 .bit_length(), 139 .bit_count(), binary_alt_transitions(139), binary_three_grams(139)[1], binary_three_grams(139)[7]),
            (209 .bit_length(), 209 .bit_count(), binary_alt_transitions(209), binary_three_grams(209)[1], binary_three_grams(209)[7]),
        )
        self.assertNotEqual(binary_four_grams(139), binary_four_grams(209))
        self.assertEqual(binary_three_grams(1489), binary_three_grams(1117))
        self.assertNotEqual(binary_four_grams(1489), binary_four_grams(1117))
        for bad_n in (-1, -8, True, False, 2.5, "8"):
            with self.assertRaises(ValueError):
                binary_four_grams(bad_n)  # type: ignore[arg-type]

        # 2. Exhaustive spec & error-path checks on choose_six_step_ternary_carry_2187 & choose_bottom_5bit_collision_1594323
        sample_r2187 = [1, 2, 4, 5, 727, 728, 730, 731, 1456, 1457, 1459, 1460, 2185, 2186]
        for r2187 in sample_r2187:
            for e1458 in (0, 1, 53, 729, 1457):
                sixes_64 = [choose_six_step_ternary_carry_2187(r2187, e1458, sb) for sb in range(64)]
                self.assertEqual(len(set(sixes_64)), 64)
                for s1, s2, s3, s4, s5, s6 in sixes_64:
                    self.assertTrue(all(si >= 1 for si in (s1, s2, s3, s4, s5, s6)))
                    tot_s = s1 + s2 + s3 + s4 + s5 + s6
                    self.assertGreaterEqual(tot_s, 12)
                    self.assertLessEqual(tot_s, 24)
                    carry_lhs = (
                        729 * 16
                        + 243 * (1 << s6)
                        + 81 * (1 << (s5 + s6))
                        + 27 * (1 << (s4 + s5 + s6))
                        + 9 * (1 << (s3 + s4 + s5 + s6))
                        + 3 * (1 << (s2 + s3 + s4 + s5 + s6))
                        + (1 << tot_s)
                    )
                    self.assertLessEqual(carry_lhs, 16 * (1 << tot_s))
                    cur_r, cur_e, cur_mod, cur_ord = r2187, e1458, 2187, 1458
                    for s_i in (s1, s2, s3, s4, s5, s6):
                        cur_e = (cur_e - s_i) % cur_ord
                        diff_m = (cur_r - pow(2, cur_e, cur_mod)) % cur_mod
                        self.assertEqual(diff_m % 3, 0)
                        cur_r = diff_m // 3
                        cur_mod //= 3
                        cur_ord = max(2, cur_ord // 3)
                        self.assertNotEqual(cur_r % 3, 0)
        for bad_r in (-1, 0, 3, 9, 729, 2187, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_six_step_ternary_carry_2187(bad_r, 0, 0)  # type: ignore[arg-type]
        for bad_e in (-1, 1458, True, False, 1.5):
            with self.assertRaises(ValueError):
                choose_six_step_ternary_carry_2187(1, bad_e, 0)  # type: ignore[arg-type]
        for bad_sb in (-1, 64, True, False, "0"):
            with self.assertRaises(ValueError):
                choose_six_step_ternary_carry_2187(1, 0, bad_sb)  # type: ignore[arg-type]

        for k_chk in (0, 1, 10, 11, 12, 53, 54, 65, 531_441, 1_062_881):
            e5_b, e4_b, e3_b, e2_b, e1_b = choose_bottom_5bit_collision_1594323(k_chk)
            self.assertGreaterEqual(e5_b, 9)
            self.assertLess(e5_b, e4_b)
            self.assertLess(e4_b, e3_b)
            self.assertLess(e3_b, e2_b)
            self.assertLess(e2_b, e1_b)
            self.assertLessEqual(e1_b, 128)
            self.assertEqual(
                (
                    pow(2, e1_b, 1_594_323)
                    + 3 * pow(2, e2_b, 1_594_323)
                    + 9 * pow(2, e3_b, 1_594_323)
                    + 27 * pow(2, e4_b, 1_594_323)
                    + 81 * pow(2, e5_b, 1_594_323)
                )
                % 1_594_323,
                pow(2, k_chk, 1_594_323),
            )
        for bad_k13 in (-1, 1_062_882, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_bottom_5bit_collision_1594323(bad_k13)  # type: ignore[arg-type]

        # 3. 12x12 (T=4, U=3) resonant-ray vs 16x16 (T=4, U=4) global u=1..5 non-vanishing & error paths
        for u_ray in range(1, 6):
            self.assertEqual(laurent_twobase_12x12_t4u3_det_matrix(1, 4, u_ray) == 0, u_ray == 1)
            self.assertNotEqual(laurent_twobase_16x16_t4u4_det_matrix(1, 4, u_ray), 0)
        for bad_laur in ((0, 5, 1), (3, 0, 1), (3, 5, 0), (-1, 5, 1), (True, 5, 1), (3, 5, "1")):
            with self.assertRaises(ValueError):
                laurent_twobase_16x16_t4u4_det_matrix(*bad_laur)  # type: ignore[arg-type]

        # 4. Boundary & 14-tier /32 cascade checks for T_diamond16 and Cone 17
        min_c17 = 1_729_382_015_289_219_893  # 2^59 * 3 - 241621050571
        full_c17 = 27_670_115_868_943_276_853  # 2^63 * 3 - 241621050571
        self.assertFalse(is_diamond16_cone17(334_901_386_675_021_909))
        self.assertFalse(is_diamond16_cone17(min_c17 - 1))
        self.assertTrue(is_diamond16_cone17(min_c17))
        self.assertFalse(is_diamond16_cone17((1 << 59) * 15 - 241_621_050_571))  # coprime23 == 5 != 1
        self.assertFalse(is_diamond16_cone17((1 << 59) * 5 - 241_621_050_571))  # x % 3 == 0 != 2
        y_c16 = cousin_diamond16_step_int(full_c17)
        self.assertEqual(y_c16, 2_594_073_362_713_432_205)
        self.assertTrue(is_diamond15_cone16(y_c16))
        self.assertGreater(cousin_diamond2_phi(y_c16), cousin_diamond2_phi(full_c17))
        self.assertEqual(cousin_diamond16_block_return(full_c17), (31, 1))
        self.assertEqual(cousin_diamond16_block_return(min_c17), (32, 1))
        self.assertEqual(cousin_diamond16_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond16_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond16_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond16_step_int(-1), -1)
        self.assertEqual(cousin_diamond16_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond16_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond16_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, min_c17, full_c17, full_c17 * den + 2):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(cousin_diamond16_step_q6(f_q6), cousin_diamond15_step_q6(f_q6))
        for n_int in (1, 2, 3, 27, min_c17, full_c17):
            self.assertEqual(cousin_diamond16_step_q6(Fraction(n_int, 1)), Fraction(cousin_diamond16_step_int(n_int), 1))

        for bad_x in (True, False, 2.5, "27670115868943276853"):
            with self.assertRaises(ValueError):
                is_diamond16_cone17(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond16_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond16_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond16_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond16_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond16_step_q6(bad_frac)

        # 5. Synthetic witness-bank check across ALL 7 Wave 19 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            # 100001011_2 = 267 -> (3*267+1)//2 = 401? 401 % 3 == 2! Check 5-var De Bruijn on 267 vs 401:
            # 267 = 100001011_2 (L=9, P=4, T=4, c001=1, c111=0), 401 = 110010001_2 (L=9, P=4, T=4, c001=2) -> use 267?
            # Instead shift 139 (10001011_2) -> 209 (11010001_2): insert 0 in 0000 run -> 100001011_2?
            # Better: 10001011_2 repeated or 10001011001_2: check 139*16+11 = 2235 -> (3*2235+1)//2 = 3353 % 3 == 2!
            # Even simpler: 267 -> 401? Wait: let's use 139 -> 209 with a brand-new synthetic ID, OR find a distinct seed:
            # 1000010011_2 = 531 (div by 3), 1000101011_2 = 555 (div by 3), 1000101101_2 = 557 -> 836;
            # 1001011011_2 = 603; 1000100011_2 = 547 -> 821:
            # 547 = 1000100011_2 (L=10, P=4, T=4, c001=2, c111=0, c0000=0, c0011=1, c0101=0)
            # 821 = 1100110101_2 (L=10, P=6 != 4).
            # How about F_neg0101 at s=2: 535 * 1025 = 548375 -> 822563? Wait: 139 = 10001011_2 -> 209 = 11010001_2;
            # prepend '110' -> 11010001011_2 = 1675 -> (3*1675+1)//2 = 2513 = 100111010001_2 (L=12 vs 11).
            # Prepend '10' -> 1010001011_2 = 651 (div by 3); prepend '100' -> 10010001011_2 = 1163 -> 1745 = 11011010001_2:
            # 1163 = 10010001011_2 (L=11, P=5, T=6, c001=2, c111=0, c0101=1)
            # 1745 = 11011010001_2 (L=11, P=6 != 5).
            # Prepend '1000' -> 100010001011_2 = 2187+... = 2187? No, (8*256 + 139) = 2187 (div by 3).
            # Prepend '10000' -> (16*256 + 139) = 4235 -> (3*4235+1)//2 = 6353!
            # Check 4235 = 1000010001011_2 (L=13, P=5, T=6, c001=2, c111=0, c0000=1, c0101=1)
            # vs 6353 = 1100011010001_2 (L=13, P=6 != 5) — wait: why did 3 * 16 = 48 = 110000_2 have P=2 vs 10000_2 P=1?
            # Because 3 * (2^k) has P=2 whereas 2^k has P=1! To preserve P, prepend `1011`? 3 * 11 = 33 (100001_2, P=2 vs 3)!
            # Try `10011_2 = 19` -> `3 * 19 = 57 = 111001_2` (P=4 vs 3). Try `10111_2 = 23` -> `3 * 23 = 69 = 1000101_2` (P=3 vs 4).
            # Try `100101_2 = 37` -> `3 * 37 = 111 = 1101111_2`. Try `10001011_2 = 139` -> `3 * 139 + 1 = 418 = 2 * 209`!
            # So repeating `100010110_2` (`278 * 256 + 139 = 71307`, div by 3) or `139 * 512 + 139 = 71307`...
            # Wait: `139 * 1024 + 139 = 142475`: `3 * 142475 + 1 = 3 * 139 * 1024 + 418 = 2 * (209 * 1024 + 209) = 2 * 214225`?
            # Check `214225 % 3`: `209 % 3 == 2`, `(2 * 1 + 2) % 3 = 1 != 2`!
            # Then `139 * (1024^2 + 1024 + 1)` -> `209 * (1 + 1 + 1) % 3 = 0`; `139 * (1024^3 + 1) = 149250113675`:
            # `209 * (1024^3 + 1) = 224410085585`, `(2 * 2) % 3 = 1`; `139 * 2048 + 139 = 284811` (div by 3);
            # `139 * 4096 + 139 = 569483` -> `(3 * 569483 + 1) // 2 = 209 * 4096 + 209 = 856273` (`% 3 == 1`);
            # `139 * 4096 * 4096 + 139 * 4096 + 139` (`3` copies -> `% 3 == 0`); `4` copies (`209 * 4 % 3 == 2`!!):
            n4_syn = 139 * ((1 << 36) + (1 << 24) + (1 << 12) + 1)
            m4_syn = (3 * n4_syn + 1) // 2
            self.assertEqual(m4_syn % 3, 2)
            self.assertEqual(
                (n4_syn.bit_length(), n4_syn.bit_count(), binary_alt_transitions(n4_syn),
                 binary_three_grams(n4_syn)[1], binary_three_grams(n4_syn)[7]),
                (m4_syn.bit_length(), m4_syn.bit_count(), binary_alt_transitions(m4_syn),
                 binary_three_grams(m4_syn)[1], binary_three_grams(m4_syn)[7]),
            )
            self.assertNotEqual(binary_four_grams(n4_syn), binary_four_grams(m4_syn))

            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_C39_4D_INV_K7_ESCAPE",
                    "seed": 27,
                    "c39_4d_multichan_inv_topleft_val": 7,
                    "c39_3d_inv_postrace_strict_rules": 39,
                    "c78_3d_inv_postrace_strict_rules": 78,
                    "c39_4d_multichan_inv_strict_rules": 39,
                    "c78_4d_multichan_inv_strict_rules": 78,
                    "c39_expanding_b_d2_strict_rules": 27,
                    "c39_w18_3d_farkas_max_pos_excess": 6,
                    "c39_3chan_on_4d_max_pos_excess": 1,
                    "kills_mechanisms": ["c39_4d_inv"],
                },
                {
                    "witness_id": "SYNTH_4GRAM_PURE_4COPIES_139",
                    "seed": n4_syn,
                    "next_compressed": m4_syn,
                    "preimage_4gram_even_sibling": 2 * m4_syn,
                    "kills_mechanisms": ["4gram_debruijn"],
                },
                {
                    "witness_id": "SYNTH_D16_CONE17_K81_M1",
                    "seed": 3 * (1 << 81) - 241_621_050_571,
                    "cousin_diamond16_next": (9 * (1 << 81) - 3 * 241_621_050_571 + 1) // 32,
                    "kills_mechanisms": ["phi2_on_diamond16"],
                },
                {
                    "witness_id": "SYNTH_ALLONES11_ESCAPE_AND_MOD729",
                    "core_word": [1] * 11 + [0] * 15 + [1],
                    "q_index": 0,
                    "allones11_prefix_weight11": 11,
                    "dyadic_mod729_span20_min_tuples": 29,
                    "kills_mechanisms": ["allones11_w13"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_M1_27STEP_ONE_BLOCK_CYCLE",
                    "numerator": (3**27) - (2**27),
                    "denominator": (2**43) - (3**27),
                    "period_k": 43,
                    "weight_w": 27,
                    "m_blocks": 1,
                    "parity_vector": [1] * 27 + [0] * 16,
                    "kills_mechanisms": ["m1_27cyc"],
                },
                {
                    "witness_id": "SYNTH_BALANCED_8BLOCK_17_2X7_68",
                    "balanced_8block_params": [[17, 2]] * 7 + [[17, 68]],
                    "kills_mechanisms": ["bal8_brox"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_LAURENT_16X16_T4U4_3_5_VS_5_8",
                    "W": 3,
                    "K": 5,
                    "laurent_16x16_t4u4_3_5_u1_det": laurent_twobase_16x16_t4u4_det_matrix(3, 5, 1),
                    "laurent_16x16_t4u4_4_7_u1_det": laurent_twobase_16x16_t4u4_det_matrix(4, 7, 1),
                    "kills_mechanisms": ["laur16_u1"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w19.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthC39Inv4D", _dynamic_pred_c39_w18_farkas_covers_inv_3d_4d_cones,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_C39_4D_INV_K7_ESCAPE"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "Synth4Gram", _dynamic_pred_four_gram_and_9var_debruijn_preimage_weight,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_4GRAM_PURE_4COPIES_139"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD16", _dynamic_pred_phi2_on_cousin_diamond16_outside_cones4to16,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D16_CONE17_K81_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthAllOnes11W13", _dynamic_pred_len11_prefix_forces_weight13_or_mod729_slope4,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_ALLONES11_ESCAPE_AND_MOD729"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthM127Cyc", _dynamic_pred_m1_no_one_block_26_to_30_odd_step_cycles,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_M1_27STEP_ONE_BLOCK_CYCLE"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthBal8Brox", _dynamic_pred_balanced_8block_six_pivot_or_het_nonhensel_brox,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("m1_q2_pos", "SYNTH_BALANCED_8BLOCK_17_2X7_68"))
            g7 = evaluate_hypothesis_against_witness_bank(
                "SynthLaur16U1", _dynamic_pred_laurent_16x16_t4u4_u1_cone_positivity,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g7["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_16X16_T4U4_3_5_VS_5_8"))

            # Also verify heterogeneous multi-spike branch of _dynamic_pred_balanced_8block_six_pivot_or_het_nonhensel_brox
            self.assertFalse(
                _dynamic_pred_balanced_8block_six_pivot_or_het_nonhensel_brox(
                    "m1_q2_pos",
                    {
                        "het_multispike_8block_params": [
                            [5, 2], [5, 2], [8, 8], [5, 2], [5, 2], [4, 4], [4, 2], [5, 2]
                        ]
                    },
                )
            )

            # 6. Verify primary ground-truth corruption detection across ALL 10 new Wave 19 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_4D_MULTICHAN_INV_AND_EXPANDING_B_ESCAPE", "c39_3d_inv_postrace_strict_rules", 38),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_4GRAM_PURE_139_TO_209_AND_1489_SYR", "preimage_4gram_even_sibling", 416),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND16_CONE17_27670115868943276853_JUMP", "cousin_diamond16_steps_to_1", 30),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES11_WEIGHT12_ESCAPE_AND_MOD729_STALL", "allones11_escape_parity_weight", 13),
                ("m1_q2_pos", "M1_DP2_29CYCLE_68629840493971_OVER_1738366812781", "weight_w", 28),
                ("m1_q2_pos", "M1_BALANCED_8BLOCK_SIX_PIVOT_ESCAPE", "balanced_8block_h0", 999),
                ("m1_q2_pos", "M1_HET_MULTISPIKE_8BLOCK_NONHENSEL_ESCAPE", "het_multispike_8block_hensel_qmin", 3),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND16_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND16_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_16X16_T4U4_U1_CONE_SIGN_FLIP_3_5_VS_4_7", "laurent_16x16_t4u4_1_4_u1_det", 1),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w19_all10.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # 7. Verify subtle secondary-field corruptions on Wave 19 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_4D_MULTICHAN_INV_AND_EXPANDING_B_ESCAPE", "c39_expanding_b_d2_strict_rules", 26),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_4GRAM_PURE_139_TO_209_AND_1489_SYR", "preimage_4gram_syr_next_odd", 1119),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND16_CONE17_27670115868943276853_JUMP", "cousin_diamond16_next", 2_594_073_362_713_432_203),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES11_WEIGHT12_ESCAPE_AND_MOD729_STALL", "dyadic_mod729_span20_min_tuples", 32),
                ("m1_q2_pos", "M1_BALANCED_8BLOCK_SIX_PIVOT_ESCAPE", "balanced_8block_seven_pivot_ub", 123),
                ("m1_q2_pos", "M1_HET_MULTISPIKE_8BLOCK_NONHENSEL_ESCAPE", "het_multispike_8block_rot2_seven_pivot_ub", 456),
                ("log2_3_convergents", "LAURENT_16X16_T4U4_U1_CONE_SIGN_FLIP_3_5_VS_4_7", "laurent_12x12_t4u3_5_2_u11_det_nonzero", 0),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w19_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # 8. Verify bool-masquerading-as-int and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_C39_4D_MULTICHAN_INV_AND_EXPANDING_B_ESCAPE",
                    {"c39_3chan_on_4d_max_pos_excess": True},
                    (),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_PREIMAGE_4GRAM_PURE_139_TO_209_AND_1489_SYR",
                    {"preimage_4gram_syr_seed": False},
                    (),
                ),
                (
                    "m1_q2_pos",
                    "M1_BALANCED_8BLOCK_SIX_PIVOT_ESCAPE",
                    {},
                    ("balanced_8block_seven_pivot_ub",),
                ),
                (
                    "m1_q2_pos",
                    "M1_HET_MULTISPIKE_8BLOCK_NONHENSEL_ESCAPE",
                    {},
                    ("het_multispike_8block_hensel_qmin",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_ALLONES11_WEIGHT12_ESCAPE_AND_MOD729_STALL",
                    {},
                    ("dyadic_mod243_span16_min_tuples",),
                ),
                (
                    "m1_q2_pos",
                    "M1_DP2_29CYCLE_68629840493971_OVER_1738366812781",
                    {},
                    ("parity_vector",),
                ),
                (
                    "log2_3_convergents",
                    "LAURENT_16X16_T4U4_U1_CONE_SIGN_FLIP_3_5_VS_4_7",
                    {"laurent_16x16_t4u4_3_5_u1_m0_confluent_divides": 1},
                    (),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w19_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # 9. Verify boundary/malformed-type corruptions return False cleanly without uncaught exceptions
            boundary_batches = (
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES11_WEIGHT12_ESCAPE_AND_MOD729_STALL", {"core_word": []}),
                    ("z_pos_high_glide", "ZPOS_PREIMAGE_4GRAM_PURE_139_TO_209_AND_1489_SYR", {"seed": "139"}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND16_1_OVER_7", {"denominator": 0}),
                    ("m1_q2_pos", "M1_HET_MULTISPIKE_8BLOCK_NONHENSEL_ESCAPE", {"het_multispike_8block_params": []}),
                    ("log2_3_convergents", "LAURENT_16X16_T4U4_U1_CONE_SIGN_FLIP_3_5_VS_4_7", {"K": -1}),
                ],
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES11_WEIGHT12_ESCAPE_AND_MOD729_STALL", {"q_index": -1}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND16_1_OVER_7", {"x0": "1/3", "numerator": 1, "denominator": 3}),
                    ("m1_q2_pos", "M1_DP2_29CYCLE_68629840493971_OVER_1738366812781", {"parity_vector": "bad"}),
                    ("m3_supercritical", "M3_COUSIN_DIAMOND16_7X1_CYCLE5", {"multiplier_q": 2}),
                ],
                [
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND16_1_OVER_7", {"orbit": ["1/0"]}),
                    (
                        "m1_q2_pos",
                        "M1_BALANCED_8BLOCK_SIX_PIVOT_ESCAPE",
                        {"balanced_8block_params": [[17, True]] + [[17, 2]] * 6 + [[17, 66]]},
                    ),
                ],
            )
            for idx_bc, batch_bc in enumerate(boundary_batches):
                bad_bc = copy.deepcopy(base_bank)
                for dom, wid, updates in batch_bc:
                    for item in bad_bc["domains"][dom]:
                        if item["witness_id"] == wid:
                            item.update(updates)
                bad_p_bc = Path(tmpdir) / f"corrupt_w19_boundary_{idx_bc}.json"
                bad_p_bc.write_text(json.dumps(bad_bc), encoding="utf-8")
                chk_bc = verify_witness_bank_ground_truth(bad_p_bc)
                self.assertFalse(chk_bc["all_witnesses_ground_truth_verified"])
                for _, wid, updates in batch_bc:
                    self.assertIn(wid, chk_bc["failed_witness_ids"], f"Missing failed ID {wid} on {updates}")

            # 10. Dynamic predicate positive, disjunct, and schema/ground-truth checks
            esc_cw_12 = [1] * 11 + [0] * 27 + [1]
            self.assertTrue(
                _dynamic_pred_len11_prefix_forces_weight13_or_mod729_slope4(
                    "z_pos_high_glide",
                    {"core_word": [1] * 13, "q_index": 0, "allones11_prefix_weight11": 11, "dyadic_mod729_span20_min_tuples": 29},
                )
            )
            self.assertTrue(
                _dynamic_pred_len11_prefix_forces_weight13_or_mod729_slope4(
                    "z_pos_high_glide",
                    {"core_word": esc_cw_12, "q_index": 0, "allones11_prefix_weight11": 11, "dyadic_mod729_span20_min_tuples": 32},
                )
            )
            self.assertTrue(
                _dynamic_pred_len11_prefix_forces_weight13_or_mod729_slope4(
                    "z_pos_high_glide",
                    {
                        "core_word": esc_cw_12,
                        "q_index": 0,
                        "allones11_prefix_weight11": 11,
                        "dyadic_mod729_span20_min_tuples": 29,
                        "dyadic_mod243_span16_min_tuples": 16,
                    },
                )
            )
            for bad_m729 in (True, 17):
                self.assertTrue(
                    _dynamic_pred_len11_prefix_forces_weight13_or_mod729_slope4(
                        "z_pos_high_glide",
                        {"core_word": esc_cw_12, "q_index": 0, "allones11_prefix_weight11": 11, "dyadic_mod729_span20_min_tuples": bad_m729},
                    )
                )
            self.assertFalse(
                _dynamic_pred_len11_prefix_forces_weight13_or_mod729_slope4(
                    "z_pos_high_glide",
                    {
                        "core_word": esc_cw_12,
                        "q_index": 0,
                        "allones11_prefix_weight11": 11,
                        "dyadic_mod729_span20_min_tuples": 29,
                        "dyadic_mod243_span16_min_tuples": 10,
                    },
                )
            )
            self.assertTrue(
                _dynamic_pred_balanced_8block_six_pivot_or_het_nonhensel_brox(
                    "m1_q2_pos",
                    {"balanced_8block_params": [[17, 2]] * 7 + [[17, 10]]},
                )
            )

        # 11. Concrete BigInt leaf check at sub-160 M_0 = 159: M = 159..162 (B = 0, 1 leaf), M = 163 (B = 1, 2 leaves), & M = 183 (B = 6, 64 leaves!)
        for b_bits, m_low in ((0, 159), (0, 160), (0, 161), (0, 162), (1, 163), (6, 183)):
            self.assertGreaterEqual(m_low, 159 + 4 * b_bits)
            k6 = (b_bits + 5) // 6
            w_low = 6 * k6 + 12
            b0_low = (3**w_low).bit_length()
            delta3_low = next(d_v for d_v in (3, 4, 5, 6) if ((b0_low + 1 + d_v) % 6) in (2, 4))
            a_low = b0_low + delta3_low
            q3_low = ((1 << (a_low + 1)) - 1) // 3
            l_low = m_low - delta3_low
            leaves_w19 = set()
            for mask_low in range(1 << b_bits):
                cur_mod = 3 ** (6 * k6 + 13)
                e_cur = l_low - 1
                r_cur = (q3_low * pow(2, e_cur, cur_mod)) % cur_mod
                top_pos = []
                m_tmp = mask_low
                for _ in range(k6):
                    s_tup = choose_six_step_ternary_carry_2187(r_cur % 2187, e_cur % 1458, m_tmp & 63)
                    m_tmp >>= 6
                    for s_st in s_tup:
                        e_cur -= s_st
                        r_cur = ((r_cur - pow(2, e_cur, cur_mod)) % cur_mod) // 3
                        cur_mod //= 3
                        top_pos.append(e_cur)
                self.assertEqual(cur_mod, 3**13)
                rhs13_l = (r_cur - (243 * 1085 + 7 * (3**11))) % (3**13)
                k_dl_l = 0 if (rhs13_l % 3) == 1 else 1
                ord_l, mod_l = 2, 3
                for _ in range(1, 13):
                    mod_nl = mod_l * 3
                    for dg_l in (0, 1, 2):
                        if pow(2, k_dl_l + dg_l * ord_l, mod_nl) == (rhs13_l % mod_nl):
                            k_dl_l += dg_l * ord_l
                            break
                    ord_l, mod_l = ord_l * 3, mod_nl
                eb5, eb4, eb3, eb2, eb1 = choose_bottom_5bit_collision_1594323(k_dl_l)
                self.assertLessEqual(eb1 + 1, e_cur)
                asc_ones = [eb5, eb4, eb3, eb2, eb1] + list(reversed(top_pos)) + [l_low - 1]
                self.assertEqual(len(asc_ones), w_low - 6)
                c_low = (3 ** (w_low - 6)) * 1085 + sum(
                    (3 ** (w_low - 7 - idx_o)) * (1 << exp_o) for idx_o, exp_o in enumerate(asc_ones)
                )
                num_low = (1 << (l_low + a_low)) - c_low
                self.assertEqual(num_low % (3**w_low), 0)
                y_low = num_low // (3**w_low)
                self.assertGreaterEqual(y_low, 1 << m_low)
                self.assertLess(y_low, 1 << (m_low + 1))
                self.assertEqual(y_low % 512, 507)
                self.assertEqual(y_low % 9, 7)
                leaves_w19.add(y_low)
            self.assertEqual(len(leaves_w19), 1 << b_bits)

        # 12. Multi-spike heterogeneous all-m [(4, 2)^(m - 2), (9, 2*m + 10), (31, 8)] & 12x12 resonant (5, 2, 11) checks
        self.assertNotEqual(laurent_twobase_12x12_t4u3_det_matrix(5, 2, 11), 0)
        self.assertEqual(pow((3**31) * 3, -1, 256) * 3, 387)
        for m_chk in range(3, 16):
            blks_ms = [(4, 2)] * (m_chk - 2) + [(9, 2 * m_chk + 10), (31, 8)]
            w_tot = sum(b[0] for b in blks_ms)
            k_tot = w_tot + sum(b[1] for b in blks_ms)
            d_ms = (1 << k_tot) - (3**w_tot)
            self.assertGreater(d_ms, 0)
            self.assertEqual(math.gcd(3, d_ms), 1)
            rot_ubs = []
            for r_j in range(m_chk):
                rot_b = blks_ms[r_j:] + blks_ms[:r_j]
                ub_j = 0
                pk_j = 0
                rw_j = w_tot
                for idx_p in range(m_chk - 2):
                    bw_j, ba_j = rot_b[idx_p]
                    rw_j -= bw_j
                    ub_j += (1 << pk_j) * (3**rw_j) * ((1 << ba_j) - 1)
                    pk_j += bw_j + ba_j
                rw_j -= rot_b[m_chk - 2][0]
                ub_j += (1 << pk_j) * (3**rw_j) * ((1 << (rot_b[m_chk - 2][1] + rot_b[m_chk - 1][1])) - 1)
                rot_ubs.append(ub_j)
            k2 = m_chk - 2
            ub_geom_sp = (
                (3 ** (4 * k2 + 9)) * ((1 << 8) - 1)
                + (1 << 39)
                * (
                    (((3 ** (4 * (k2 - 1))) - (1 << (6 * (k2 - 1)))) * (3**13) * 3) // (81 - 64)
                    + (1 << (6 * (k2 - 1))) * (3**9) * ((1 << (2 * m_chk + 12)) - 1)
                )
            )
            ub_rot_sp = rot_ubs[m_chk - 1]
            self.assertEqual(ub_rot_sp, ub_geom_sp)
            if m_chk in (3, 4):
                # Non-Hensel (3 * D) fails across ALL m_chk cyclic rotations, whereas s = 8 Hensel (129 * 3 = 387 * D) crushes it by > 22x!
                for ub_any in rot_ubs:
                    self.assertGreaterEqual(ub_any, 3 * d_ms)
            self.assertLess(22 * ub_rot_sp, 387 * d_ms)

    def test_wave19_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import json
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 77)
        self.assertGreaterEqual(res["theorems_audited"], 2513)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 625)
        self.assertTrue(any(Path(p).name == "Wave19WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave19WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w19_theorems = (
            "twosided_c39_c78_expanding_b_and_t_toprow_impossibility",
            "simultaneous_d3_invertible_and_d4_multichannel_farkas_locks",
            "laurent_12x12_t4u3_u6_to_9_nonvanishing_and_resonant_mod243_elimination",
            "laurent_16x16_t4u4_cone_flip_confluent_and_u1_to_5_nonvanishing",
            "binary_four_gram_debruijn_syzygies",
            "eventual_nine_var_and_complete_4gram_exp_impossibility",
            "cousin_diamond16_q6_noninteger_avoids_cone17",
            "cousin_diamond16_hensel_inv_and_nat_int_q6_agreement",
            "cousin_diamond16_outside_cones4to17_descent_and_nonreentry",
            "cousin_diamond16_cones4to17_exact_return",
            "cousin_diamond16_global_convergence",
            "cousin_diamond16_fourteen_tier_cascade_and_laurent_impossibility",
            "cousin_diamond16_counter_model_separation",
            "markovShift_mod1062882_bijection_and_mod4096_prefix216_lift",
            "mod243_span16_and_mod729_span20_stalls_and_mod2187_six_step_macro_cert",
            "dyadic_window_sub160_5bit_collision_slope4_exponential_occupancy",
            "leftAnchoredDP2_no_1_to_30_cycles_and_heterogeneous_m_block_exclusions",
            "m_block_all_m_multispike_hensel_brox_and_8block_elimination",
        )
        for thm in w19_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(
            ax_map["cousin_diamond16_counter_model_separation"],
            [],
            "Expected [] axioms on cousin_diamond16_counter_model_separation",
        )
        for cf_thm in (
            "binary_four_gram_debruijn_syzygies",
            "cousin_diamond16_q6_noninteger_avoids_cone17",
            "mod243_span16_and_mod729_span20_stalls_and_mod2187_six_step_macro_cert",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[cf_thm],
                f"Expected choice-free proof on {cf_thm}: {ax_map[cf_thm]}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 19 Lean modules
        for w19_mod in ("Wave19WholeSpaceCore.lean", "Wave19WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w19_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w19_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w19_mod}: {import_lines}",
            )

        w19_src = (
            (pkg_dir / "CollatzFormal/Wave19WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave19WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w19_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w19_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w19_src)
        public_doc_matches = [m for m in doc_matches if not m[1].strip()]
        self.assertEqual(len(public_doc_matches), 18)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave19WholeSpaceCore.lean",
            "CollatzFormal/Wave19WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w19_src)

        # Verify all Wave-19 Lean declaration identifiers cited in docs/JSON actually exist in CollatzFormal/*.lean
        lean_decl_pat = re.compile(
            r"^(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_']+)",
            flags=re.M,
        )
        all_lean_decls = {
            m_d.group(1)
            for lf in (pkg_dir / "CollatzFormal").glob("*.lean")
            for m_d in lean_decl_pat.finditer(lf.read_text(encoding="utf-8"))
        }
        self.assertIn("invPosTraceMat3DC39", all_lean_decls)
        self.assertIn("multiChanInvMat4DC39", all_lean_decls)
        self.assertIn("laurentTwoBaseT4U4Mat16", all_lean_decls)
        for doc_rel in ("PROOF_SPACE_LEDGER.md", "MATHEMATICAL_FINDINGS.md", "README.md", "witness_bank.json"):
            doc_t = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for tick in set(re.findall(r"`([A-Za-z_][A-Za-z0-9_']*)`", doc_t)):
                if any(
                    kw in tick
                    for kw in (
                        "Mat2DC",
                        "Mat3DC",
                        "Mat4DC",
                        "Mat12",
                        "Mat16",
                        "MatTower",
                        "diamond16",
                        "Diamond16",
                        "1062882",
                        "1594323",
                        "SixStepTernaryCarry",
                    )
                ):
                    self.assertIn(tick, all_lean_decls, f"Dangling Lean identifier {tick!r} in {doc_rel}")

        # Verify all witness IDs cited across Lean, Markdown, JSON, and non-test Python files exist in witness_bank.json
        wb_json = json.loads((pkg_dir / "witness_bank.json").read_text(encoding="utf-8"))
        all_witness_ids = {
            entry["witness_id"]
            for dom_entries in wb_json["domains"].values()
            for entry in dom_entries
        }
        witness_ref_pat = re.compile(
            r"\b((?:BEUKERS|CONV|COPRIME|LAURENT|M1|M2|M3|PADE|RECIPROCITY|ZPOS)_[A-Z0-9_]{5,})\b"
        )
        for chk_path in (
            *(pkg_dir / "CollatzFormal").glob("*.lean"),
            pkg_dir / "PROOF_SPACE_LEDGER.md",
            pkg_dir / "MATHEMATICAL_FINDINGS.md",
            pkg_dir / "README.md",
            pkg_dir / "witness_bank.json",
            pkg_dir / "cs_cegar_redteam.py",
        ):
            chk_txt = chk_path.read_text(encoding="utf-8")
            for wid_ref in set(witness_ref_pat.findall(chk_txt)):
                self.assertIn(
                    wid_ref,
                    all_witness_ids,
                    f"Dangling witness ID {wid_ref!r} in {chk_path.name}",
                )

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave19_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 19 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond16=True, D=True", out)
        self.assertLess(
            out.index("[Wave 18 Whole-Space Proof Loop]"),
            out.index("[Wave 19 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 19 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w19 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 157,
            "witness_bank_falsified_count": 68,
            "witness_bank_ground_truth_verified": True,
            "front_a_expanding_b_multichan_4d_and_dp2_30cycle_het_m": {
                "c39_c78_expanding_b_and_3d_4d_inv_gt_verified": True,
                "simultaneous_3d_inv_and_4d_multichan_farkas_verified": False,
                "dp2_no_1_30_cycles_and_het_m_block_exclusions_verified": True,
            },
            "front_b_12x12_u9_resonant_16x16_t4u4_and_multispike_brox": {
                "laurent_12x12_t4u3_u6_to_9_and_resonant_mod243_verified": False,
                "laurent_16x16_t4u4_cone_flip_and_u1_to_5_nonvanishing_verified": True,
                "all_m_multispike_hensel_brox_and_8block_verified": True,
            },
            "front_c_complete_4gram_debruijn_exp_and_diamond16": {
                "four_gram_debruijn_syzygies_and_8_periodic_families_verified": False,
                "cousin_diamond16_outside_cones4to17_descent_verified": True,
                "cousin_diamond16_cone17_14tier_cascade_verified": False,
                "cousin_diamond16_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond16_countermodels_verified": True,
            },
            "front_d_markov_mod1062882_and_sub160_slope4_exponential_occupancy": {
                "markov_mod1062882_and_mod4096_prefix216_lift_verified": False,
                "all108_len11_escapes_verified": True,
                "mod243_span16_and_mod729_span20_stalls_verified": True,
                "sub160_5bit_collision_slope4_exponential_occupancy_verified": True,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave19_whole_space_campaign",
            return_value=failed_w19,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond16=False, D=False", buf_fail.getvalue())


class TestWave20WholeSpaceCampaign(unittest.TestCase):
    """Wave 20 whole-space proof campaign, witness-bank red-team, Lean 4 kernel, and CLI gates."""

    def test_wave20_exports_and_whole_space_campaign_gates(self) -> None:
        from collatz_analysis import (
            audit_w20_front_a_full_nonblocktri_quadratic_norm_and_dp2_35cycle_alt_k,
            audit_w20_front_b_16x16_u9_tropical_12x12_u13_mod729_and_alt_brox,
            audit_w20_front_c_complete_5gram_debruijn_exp_and_diamond17,
            audit_w20_front_d_markov_mod3188646_and_sub125_rate_7_over_26_exponential_occupancy,
            binary_five_grams,
            choose_bottom_6bit_collision_4782969,
            choose_seven_step_ternary_carry_6561,
            cousin_diamond17_block_return,
            cousin_diamond17_step_int,
            cousin_diamond17_step_q6,
            generate_full_proof_suite_report,
            is_diamond17_cone18,
            run_wave20_whole_space_campaign,
        )

        w20 = run_wave20_whole_space_campaign()
        self.assertTrue(w20["passed"])
        self.assertEqual(w20["verdict"], "REDTEAM-PASSED")
        self.assertTrue(w20["universality_gate_passed"])
        self.assertGreaterEqual(w20["witness_bank_total_entries"], 167)
        self.assertGreaterEqual(w20["witness_bank_falsified_count"], 72)
        self.assertTrue(w20["witness_bank_ground_truth_verified"])

        fa = audit_w20_front_a_full_nonblocktri_quadratic_norm_and_dp2_35cycle_alt_k()
        self.assertTrue(fa["c39_c78_quadratic_norm_and_full_nonblocktri_gt_verified"])
        self.assertTrue(fa["simultaneous_full_nonblocktri_3d_4d_farkas_verified"])
        self.assertTrue(fa["dp2_no_1_35_cycles_and_alt_k_spike_exclusions_verified"])

        fb = audit_w20_front_b_16x16_u9_tropical_12x12_u13_mod729_and_alt_brox()
        self.assertTrue(fb["laurent_16x16_t4u4_u6_to_9_and_tropical_2adic_3adic_verified"])
        self.assertTrue(fb["laurent_12x12_t4u3_u10_to_13_and_resonant_mod729_verified"])
        self.assertTrue(fb["alt_k_spike_multiprime_hensel_brox_and_9block_verified"])

        fc = audit_w20_front_c_complete_5gram_debruijn_exp_and_diamond17()
        self.assertTrue(fc["five_gram_debruijn_syzygies_and_16_periodic_families_verified"])
        self.assertTrue(fc["cousin_diamond17_outside_cones4to18_descent_verified"])
        self.assertTrue(fc["cousin_diamond17_cone18_15tier_cascade_verified"])
        self.assertTrue(fc["cousin_diamond17_hensel_inv_and_int_q6_verified"])
        self.assertTrue(fc["cousin_diamond17_countermodels_verified"])

        fd = audit_w20_front_d_markov_mod3188646_and_sub125_rate_7_over_26_exponential_occupancy()
        self.assertTrue(fd["markov_mod3188646_and_mod8192_prefix432_lift_verified"])
        self.assertTrue(fd["all216_len12_escapes_verified"])
        self.assertTrue(fd["mod2187_and_mod6561_stalls_verified"])
        self.assertTrue(fd["sub125_6bit_collision_rate_7_over_26_exponential_occupancy_verified"])
        self.assertLessEqual(fd["sub125_min_m0"], 125)
        self.assertEqual(fd["sub125_min_m0"], 124)
        self.assertEqual(fd["sub125_rate_num"], 7)
        self.assertEqual(fd["sub125_rate_den"], 26)
        self.assertGreater(fd["sub125_rate_num"] * 4, fd["sub125_rate_den"])

        # Sanity-check imported callables directly
        self.assertEqual(binary_five_grams(15), (0,) * 32)
        self.assertEqual(binary_five_grams(16), (0,) * 16 + (1,) + (0,) * 15)
        self.assertTrue(is_diamond17_cone18(221_360_928_240_191_817_869))
        self.assertEqual(cousin_diamond17_step_int(221_360_928_240_191_817_869), 83_010_348_090_071_931_701)
        self.assertEqual(cousin_diamond17_block_return(221_360_928_240_191_817_869), (32, 1))
        self.assertEqual(cousin_diamond17_block_return(13_835_057_410_959_362_189), (34, 1))
        self.assertEqual(cousin_diamond17_step_q6(1), 2)
        self.assertEqual(len(choose_seven_step_ternary_carry_6561(1, 0, 0)), 7)
        self.assertEqual(len(choose_bottom_6bit_collision_4782969(0)), 6)

        suite_rep = _get_cached_full_proof_suite_report(generate_full_proof_suite_report)
        self.assertIn("wave20_whole_space_campaign", suite_rep)
        self.assertTrue(suite_rep["wave20_whole_space_campaign"]["passed"])

    def test_wave20_edge_cases_error_paths_and_witness_corruption(self) -> None:
        import copy
        from fractions import Fraction
        import json
        import math
        import tempfile
        from collatz_analysis.cs_cegar_redteam import (
            _dynamic_pred_balanced_9block_seven_pivot_or_het_nonhensel_brox,
            _dynamic_pred_c39_w19_farkas_covers_full_nonblocktri_or_quadratic_norm,
            _dynamic_pred_five_gram_and_17var_debruijn_preimage_weight,
            _dynamic_pred_laurent_12x12_mod243_covers_ray_5_34,
            _dynamic_pred_len12_prefix_forces_weight14_or_mod2187_mod6561_sub4,
            _dynamic_pred_m1_no_one_block_31_to_35_odd_step_cycles,
            _dynamic_pred_phi2_on_cousin_diamond17_outside_cones4to17,
            binary_alt_transitions,
            binary_five_grams,
            binary_four_grams,
            binary_three_grams,
            choose_bottom_6bit_collision_4782969,
            choose_seven_step_ternary_carry_6561,
            cousin_diamond2_phi,
            cousin_diamond16_step_q6,
            cousin_diamond17_block_return,
            cousin_diamond17_step_int,
            cousin_diamond17_step_q6,
            evaluate_hypothesis_against_witness_bank,
            is_diamond16_cone17,
            is_diamond17_cone18,
            laurent_twobase_12x12_t4u3_det_matrix,
            laurent_twobase_16x16_t4u4_det_matrix,
            load_witness_bank,
            verify_witness_bank_ground_truth,
        )

        # 1. Binary 5-gram De Bruijn vertex-flow syzygies, boundary inputs (0..530), & error paths
        for small_n in range(16):
            self.assertEqual(binary_five_grams(small_n), (0,) * 32)
        for p16 in range(16, 32):
            expected_32 = tuple(1 if idx == p16 else 0 for idx in range(32))
            self.assertEqual(binary_five_grams(p16), expected_32)
        for n_chk in range(16, 530):
            l_c = n_chk.bit_length()
            g4 = binary_four_grams(n_chk)
            g5 = binary_five_grams(n_chk)
            lsb4 = n_chk & 15
            msb4 = n_chk >> (l_c - 4)
            self.assertEqual(sum(g5) + 4, l_c)
            for v4 in range(16):
                self.assertEqual(g5[2 * v4] + g5[2 * v4 + 1] + (1 if lsb4 == v4 else 0), g4[v4])
                self.assertEqual(g5[v4] + g5[16 + v4] + (1 if msb4 == v4 else 0), g4[v4])
        # Pure 5-gram separations: 311 -> 467 (even 934) & 2-step Syracuse 3131 -> 4697 -> 3523
        g3_311, g3_467 = binary_three_grams(311), binary_three_grams(467)
        g4_311, g4_467 = binary_four_grams(311), binary_four_grams(467)
        self.assertEqual(
            (311 .bit_length(), 311 .bit_count(), binary_alt_transitions(311), g3_311[1], g3_311[7], g4_311[0], g4_311[3], g4_311[5], g4_311[15]),
            (467 .bit_length(), 467 .bit_count(), binary_alt_transitions(467), g3_467[1], g3_467[7], g4_467[0], g4_467[3], g4_467[5], g4_467[15]),
        )
        self.assertNotEqual(binary_five_grams(311), binary_five_grams(467))
        self.assertEqual(binary_four_grams(3131), binary_four_grams(3523))
        self.assertNotEqual(binary_five_grams(3131), binary_five_grams(3523))
        for bad_n in (-1, -16, True, False, 2.5, "16"):
            with self.assertRaises(ValueError):
                binary_five_grams(bad_n)  # type: ignore[arg-type]

        # 2. Exhaustive spec & error-path checks on choose_seven_step_ternary_carry_6561 & choose_bottom_6bit_collision_4782969
        sample_r6561 = [1, 2, 844, 1564, 2185, 2188, 5938, 6559, 6560]
        for r6561 in sample_r6561:
            for e4374 in (0, 1, 53, 2187, 4373):
                sevens_128 = [choose_seven_step_ternary_carry_6561(r6561, e4374, sb) for sb in range(128)]
                self.assertEqual(len(set(sevens_128)), 128)
                for s1, s2, s3, s4, s5, s6, s7 in sevens_128:
                    self.assertTrue(all(si >= 1 for si in (s1, s2, s3, s4, s5, s6, s7)))
                    tot_s = s1 + s2 + s3 + s4 + s5 + s6 + s7
                    self.assertGreaterEqual(tot_s, 15)
                    self.assertLessEqual(tot_s, 26)
                    s_val = (
                        729
                        + 243 * (1 << s7)
                        + 81 * (1 << (s6 + s7))
                        + 27 * (1 << (s5 + s6 + s7))
                        + 9 * (1 << (s4 + s5 + s6 + s7))
                        + 3 * (1 << (s3 + s4 + s5 + s6 + s7))
                        + (1 << (tot_s - s1))
                    )
                    self.assertLessEqual(10935 + s_val, 5 * (1 << tot_s))
                    cur_r, cur_e, cur_mod, cur_ord = r6561, e4374, 6561, 4374
                    for s_i in (s1, s2, s3, s4, s5, s6, s7):
                        cur_e = (cur_e - s_i) % cur_ord
                        diff_m = (cur_r - pow(2, cur_e, cur_mod)) % cur_mod
                        self.assertEqual(diff_m % 3, 0)
                        cur_r = diff_m // 3
                        cur_mod //= 3
                        cur_ord = max(2, cur_ord // 3)
                        self.assertNotEqual(cur_r % 3, 0)
        for bad_r in (-1, 0, 3, 9, 2187, 6561, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_seven_step_ternary_carry_6561(bad_r, 0, 0)  # type: ignore[arg-type]
        for bad_e in (-1, 4374, True, False, 1.5):
            with self.assertRaises(ValueError):
                choose_seven_step_ternary_carry_6561(1, bad_e, 0)  # type: ignore[arg-type]
        for bad_sb in (-1, 128, True, False, "0"):
            with self.assertRaises(ValueError):
                choose_seven_step_ternary_carry_6561(1, 0, bad_sb)  # type: ignore[arg-type]

        for k_chk in (0, 1, 26, 27, 28, 123_456, 1_594_323, 3_188_645):
            e6_b, e5_b, e4_b, e3_b, e2_b, e1_b = choose_bottom_6bit_collision_4782969(k_chk)
            self.assertGreaterEqual(e6_b, 9)
            self.assertLess(e6_b, e5_b)
            self.assertLess(e5_b, e4_b)
            self.assertLess(e4_b, e3_b)
            self.assertLess(e3_b, e2_b)
            self.assertLess(e2_b, e1_b)
            self.assertLessEqual(e1_b, 91)
            self.assertEqual(
                (
                    pow(2, e1_b, 4_782_969)
                    + 3 * pow(2, e2_b, 4_782_969)
                    + 9 * pow(2, e3_b, 4_782_969)
                    + 27 * pow(2, e4_b, 4_782_969)
                    + 81 * pow(2, e5_b, 4_782_969)
                    + 243 * pow(2, e6_b, 4_782_969)
                )
                % 4_782_969,
                pow(2, k_chk, 4_782_969),
            )
        for bad_k14 in (-1, 3_188_646, True, False, "1"):
            with self.assertRaises(ValueError):
                choose_bottom_6bit_collision_4782969(bad_k14)  # type: ignore[arg-type]

        # 3. 16x16 (T=4, U=4) global u=6..9 + tropical valuation locks & 12x12 (T=4, U=3) u=10..13 + mod 729 ray (5, 34)
        for u_hi in range(6, 10):
            self.assertNotEqual(laurent_twobase_16x16_t4u4_det_matrix(1, 4, u_hi), 0)
            self.assertNotEqual(laurent_twobase_16x16_t4u4_det_matrix(3, 5, u_hi), 0)
        d16_35_u1 = laurent_twobase_16x16_t4u4_det_matrix(3, 5, 1)
        self.assertEqual((d16_35_u1 - (1 << 16) * (3**36) * (5**24)) % (1 << 17), 0)
        self.assertEqual((d16_35_u1 - (1 << 36) * (3**16) * (3**24)) % (3**17), 0)
        for u_12 in range(10, 14):
            self.assertNotEqual(laurent_twobase_12x12_t4u3_det_matrix(5, 34, u_12), 0)
        qu17_5_34 = ((1 << 17) - 1) * 34 * 34 + 3 * ((1 << 17) + 1) * 5 * 34 + 2 * ((1 << 17) - 1) * 5 * 5
        self.assertEqual(qu17_5_34 % 243, 0)
        self.assertEqual(qu17_5_34 % 729, 486)

        # 4. Boundary & 15-tier /8 cascade checks for T_diamond17 and Cone 18
        min_c18 = 13_835_057_410_959_362_189  # 2^62 * 3 - 644322801523
        full_c18 = 221_360_928_240_191_817_869  # 2^66 * 3 - 644322801523
        self.assertFalse(is_diamond17_cone18(27_670_115_868_943_276_853))
        self.assertFalse(is_diamond17_cone18(4_611_685_374_104_586_381 - 1))
        self.assertTrue(is_diamond17_cone18(min_c18))
        self.assertFalse(is_diamond17_cone18((1 << 62) * 15 - 644_322_801_523))  # coprime23 == 5 != 1
        self.assertFalse(is_diamond17_cone18((1 << 62) * 1 - 644_322_801_523))  # x % 3 == 0 != 2
        y_c17 = cousin_diamond17_step_int(full_c18)
        self.assertEqual(y_c17, 83_010_348_090_071_931_701)
        self.assertTrue(is_diamond16_cone17(y_c17))
        self.assertGreater(cousin_diamond2_phi(y_c17), cousin_diamond2_phi(full_c18))
        self.assertEqual(cousin_diamond17_block_return(full_c18), (32, 1))
        self.assertEqual(cousin_diamond17_block_return(min_c18), (34, 1))
        self.assertEqual(cousin_diamond17_block_return(1), (0, 1))
        self.assertEqual(cousin_diamond17_block_return(2), (1, 1))
        self.assertEqual(cousin_diamond17_block_return(3), (1, 5))
        self.assertEqual(cousin_diamond17_step_int(-1), -1)
        self.assertEqual(cousin_diamond17_step_int(-5), -7)
        cyc_7x1 = [5]
        for _ in range(5):
            cyc_7x1.append(cousin_diamond17_step_int(cyc_7x1[-1], q=7))
        self.assertEqual(cyc_7x1, [5, 18, 9, 32, 10, 5])

        cyc_1_7 = [Fraction(1, 7)]
        for _ in range(5):
            cyc_1_7.append(cousin_diamond17_step_q6(cyc_1_7[-1]))
        self.assertEqual(cyc_1_7[5], Fraction(1, 7))
        for den in (5, 7, 11, 13):
            for num in (1, 19, min_c18, full_c18, full_c18 * den + 2):
                f_q6 = Fraction(num, den)
                if f_q6.denominator > 1:
                    self.assertEqual(cousin_diamond17_step_q6(f_q6), cousin_diamond16_step_q6(f_q6))
        for n_int in (1, 2, 3, 27, min_c18, full_c18):
            self.assertEqual(cousin_diamond17_step_q6(Fraction(n_int, 1)), Fraction(cousin_diamond17_step_int(n_int), 1))

        for bad_x in (True, False, 2.5, "221360928240191817869"):
            with self.assertRaises(ValueError):
                is_diamond17_cone18(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond17_step_int(bad_x)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                cousin_diamond17_step_q6(bad_x)  # type: ignore[arg-type]
        for bad_mul in (1, 2, 4, -3, True):
            with self.assertRaises(ValueError):
                cousin_diamond17_step_int(7, q=bad_mul)  # type: ignore[arg-type]
        for bad_pos in (0, -1, True):
            with self.assertRaises(ValueError):
                cousin_diamond17_block_return(bad_pos)  # type: ignore[arg-type]
        for bad_frac in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)):
            with self.assertRaises(ValueError):
                cousin_diamond17_step_q6(bad_frac)

        # 5. Synthetic witness-bank check across ALL 7 Wave 20 dynamic predicates (proving zero hardcoded IDs)
        base_bank = load_witness_bank()
        with tempfile.TemporaryDirectory() as tmpdir:
            synth_bank = copy.deepcopy(base_bank)
            synth_bank["falsified_hypotheses"] = []
            n5_syn = 18_871
            m5_syn = 28_307
            self.assertEqual((3 * n5_syn + 1) // 2, m5_syn)
            self.assertEqual(m5_syn % 3, 2)
            gs3_s, gm3_s = binary_three_grams(n5_syn), binary_three_grams(m5_syn)
            gs4_s, gm4_s = binary_four_grams(n5_syn), binary_four_grams(m5_syn)
            self.assertEqual(
                (n5_syn.bit_length(), n5_syn.bit_count(), binary_alt_transitions(n5_syn),
                 gs3_s[1], gs3_s[7], gs4_s[0], gs4_s[3], gs4_s[5], gs4_s[15]),
                (m5_syn.bit_length(), m5_syn.bit_count(), binary_alt_transitions(m5_syn),
                 gm3_s[1], gm3_s[7], gm4_s[0], gm4_s[3], gm4_s[5], gm4_s[15]),
            )
            self.assertGreater(binary_five_grams(n5_syn)[13], binary_five_grams(m5_syn)[13])

            synth_bank["domains"]["z_pos_high_glide"] = [
                {
                    "witness_id": "SYNTH_C39_FULL_NB_K5_ESCAPE",
                    "seed": 27,
                    "c39_full_nonblocktri_topleft_val": 5,
                    "c39_3d_full_nonblocktri_strict_rules": 39,
                    "c78_3d_full_nonblocktri_strict_rules": 78,
                    "c39_4d_full_nonblocktri_strict_rules": 39,
                    "c78_4d_full_nonblocktri_strict_rules": 78,
                    "c39_w19_3d_farkas_max_pos_excess": 9,
                    "c39_w19_4d_farkas_max_pos_excess": 6,
                    "c39_parikh_quadratic_strict_rules": 0,
                    "kills_mechanisms": ["c39_full_nb"],
                },
                {
                    "witness_id": "SYNTH_5GRAM_PURE_18871_TO_28307",
                    "seed": n5_syn,
                    "next_compressed": m5_syn,
                    "preimage_5gram_even_sibling": 2 * m5_syn,
                    "kills_mechanisms": ["5gram_debruijn"],
                },
                {
                    "witness_id": "SYNTH_D17_CONE18_K70_M1",
                    "seed": 3 * (1 << 70) - 644_322_801_523,
                    "cousin_diamond17_next": (9 * (1 << 70) - 3 * 644_322_801_523 + 1) // 8,
                    "kills_mechanisms": ["phi2_on_diamond17"],
                },
                {
                    "witness_id": "SYNTH_ALLONES12_ESCAPE_AND_MOD6561",
                    "core_word": [1] * 12 + [0] * 44 + [1],
                    "q_index": 0,
                    "allones12_prefix_weight12": 12,
                    "dyadic_mod2187_span18_min_tuples": 5,
                    "dyadic_mod2187_span23_min_tuples": 60,
                    "dyadic_mod6561_span25_min_tuples": 88,
                    "kills_mechanisms": ["allones12_w14"],
                },
            ]
            synth_bank["domains"]["m1_q2_pos"] = [
                {
                    "witness_id": "SYNTH_M1_32STEP_ONE_BLOCK_CYCLE",
                    "numerator": (3**32) - (2**32),
                    "denominator": (2**51) - (3**32),
                    "period_k": 51,
                    "weight_w": 32,
                    "m_blocks": 1,
                    "parity_vector": [1] * 32 + [0] * 19,
                    "kills_mechanisms": ["m1_32cyc"],
                },
                {
                    "witness_id": "SYNTH_BALANCED_9BLOCK_17_2X8_76",
                    "balanced_9block_params": [[17, 2]] * 8 + [[17, 76]],
                    "kills_mechanisms": ["bal9_brox"],
                },
            ]
            synth_bank["domains"]["log2_3_convergents"] = [
                {
                    "witness_id": "SYNTH_LAURENT_12X12_RAY_5_34_MOD243",
                    "W": 5,
                    "K": 34,
                    "laurent_12x12_t4u3_ray_5_34_u17_qu_mod243": 0,
                    "laurent_12x12_t4u3_ray_5_34_u17_qu_mod729": 486,
                    "kills_mechanisms": ["laur12_mod243"],
                }
            ]
            synth_p = Path(tmpdir) / "synth_w20.json"
            synth_p.write_text(json.dumps(synth_bank), encoding="utf-8")

            g1 = evaluate_hypothesis_against_witness_bank(
                "SynthC39FullNB", _dynamic_pred_c39_w19_farkas_covers_full_nonblocktri_or_quadratic_norm,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g1["minimal_failure"], ("z_pos_high_glide", "SYNTH_C39_FULL_NB_K5_ESCAPE"))
            g2 = evaluate_hypothesis_against_witness_bank(
                "Synth5Gram", _dynamic_pred_five_gram_and_17var_debruijn_preimage_weight,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g2["minimal_failure"], ("z_pos_high_glide", "SYNTH_5GRAM_PURE_18871_TO_28307"))
            g3 = evaluate_hypothesis_against_witness_bank(
                "SynthD17", _dynamic_pred_phi2_on_cousin_diamond17_outside_cones4to17,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g3["minimal_failure"], ("z_pos_high_glide", "SYNTH_D17_CONE18_K70_M1"))
            g4 = evaluate_hypothesis_against_witness_bank(
                "SynthAllOnes12W14", _dynamic_pred_len12_prefix_forces_weight14_or_mod2187_mod6561_sub4,
                domains=("z_pos_high_glide",), bank_path=synth_p,
            )
            self.assertEqual(g4["minimal_failure"], ("z_pos_high_glide", "SYNTH_ALLONES12_ESCAPE_AND_MOD6561"))
            g5 = evaluate_hypothesis_against_witness_bank(
                "SynthM132Cyc", _dynamic_pred_m1_no_one_block_31_to_35_odd_step_cycles,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g5["minimal_failure"], ("m1_q2_pos", "SYNTH_M1_32STEP_ONE_BLOCK_CYCLE"))
            g6 = evaluate_hypothesis_against_witness_bank(
                "SynthBal9Brox", _dynamic_pred_balanced_9block_seven_pivot_or_het_nonhensel_brox,
                domains=("m1_q2_pos",), bank_path=synth_p,
            )
            self.assertEqual(g6["minimal_failure"], ("m1_q2_pos", "SYNTH_BALANCED_9BLOCK_17_2X8_76"))
            g7 = evaluate_hypothesis_against_witness_bank(
                "SynthLaur12Mod243", _dynamic_pred_laurent_12x12_mod243_covers_ray_5_34,
                domains=("log2_3_convergents",), bank_path=synth_p,
            )
            self.assertEqual(g7["minimal_failure"], ("log2_3_convergents", "SYNTH_LAURENT_12X12_RAY_5_34_MOD243"))

            self.assertFalse(
                _dynamic_pred_balanced_9block_seven_pivot_or_het_nonhensel_brox(
                    "m1_q2_pos",
                    {
                        "het_multispike_9block_params": [
                            [4, 2], [4, 2], [8, 8], [4, 2], [4, 2], [3, 2], [5, 2], [4, 2], [5, 2]
                        ]
                    },
                )
            )

            # 6. Verify primary ground-truth corruption detection across ALL 10 new Wave 20 witnesses
            corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_FULL_NONBLOCKTRI_3D_4D_AND_QUADRATIC_NORM_LOCK", "c39_3d_full_nonblocktri_strict_rules", 38),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_5GRAM_PURE_311_TO_467_AND_3131_SYR2", "preimage_5gram_even_sibling", 932),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND17_CONE18_221360928240191817869_JUMP", "cousin_diamond17_steps_to_1", 31),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES12_WEIGHT13_ESCAPE_AND_MOD2187_MOD6561_STALLS", "allones12_escape_parity_weight", 14),
                ("m1_q2_pos", "M1_DP2_34CYCLE_3335432903959477_OVER_267443361963083", "weight_w", 33),
                ("m1_q2_pos", "M1_BALANCED_9BLOCK_SEVEN_PIVOT_ESCAPE", "balanced_9block_h0", 999),
                ("m1_q2_pos", "M1_HET_MULTISPIKE_9BLOCK_NONHENSEL_ESCAPE", "het_multispike_9block_hensel_qmin", 3),
                ("m1_q2_pos", "M1_COUSIN_DIAMOND17_1_OVER_7", "orbit", ["1/7", "5/7", "11/7", "20/7", "3/7"]),
                ("m3_supercritical", "M3_COUSIN_DIAMOND17_7X1_CYCLE5", "orbit", [5, 18, 9, 32, 11]),
                ("log2_3_convergents", "LAURENT_16X16_T4U4_TROPICAL_2ADIC_3ADIC_AND_12X12_MOD729_RAY_5_34", "laurent_12x12_t4u3_ray_5_34_u17_qu_mod729", 243),
            ]
            bad_b = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in corruptions:
                for item in bad_b["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p = Path(tmpdir) / "corrupt_w20_all10.json"
            bad_p.write_text(json.dumps(bad_b), encoding="utf-8")
            chk = verify_witness_bank_ground_truth(bad_p)
            self.assertFalse(chk["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in corruptions:
                self.assertIn(wid, chk["failed_witness_ids"], f"Missed corruption on {wid}")

            # 7. Verify subtle secondary-field corruptions on Wave 20 witnesses
            subtle_corruptions = [
                ("z_pos_high_glide", "ZPOS_C39_FULL_NONBLOCKTRI_3D_4D_AND_QUADRATIC_NORM_LOCK", "c39_parikh_quadratic_strict_rules", 1),
                ("z_pos_high_glide", "ZPOS_PREIMAGE_5GRAM_PURE_311_TO_467_AND_3131_SYR2", "preimage_5gram_syr2_end", 3525),
                ("z_pos_high_glide", "ZPOS_COUSIN_DIAMOND17_CONE18_221360928240191817869_JUMP", "cousin_diamond17_next", 83_010_348_090_071_931_699),
                ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES12_WEIGHT13_ESCAPE_AND_MOD2187_MOD6561_STALLS", "dyadic_mod6561_span25_min_tuples", 128),
                ("m1_q2_pos", "M1_BALANCED_9BLOCK_SEVEN_PIVOT_ESCAPE", "balanced_9block_eight_pivot_ub", 123),
                ("m1_q2_pos", "M1_HET_MULTISPIKE_9BLOCK_NONHENSEL_ESCAPE", "het_multispike_9block_rot2_eight_pivot_ub", 456),
                ("log2_3_convergents", "LAURENT_16X16_T4U4_TROPICAL_2ADIC_3ADIC_AND_12X12_MOD729_RAY_5_34", "laurent_16x16_t4u4_u6_3_5_nonzero", False),
            ]
            bad_b2 = copy.deepcopy(base_bank)
            for dom, wid, field, bad_val in subtle_corruptions:
                for item in bad_b2["domains"][dom]:
                    if item["witness_id"] == wid:
                        item[field] = bad_val
            bad_p2 = Path(tmpdir) / "corrupt_w20_subtle.json"
            bad_p2.write_text(json.dumps(bad_b2), encoding="utf-8")
            chk2 = verify_witness_bank_ground_truth(bad_p2)
            self.assertFalse(chk2["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in subtle_corruptions:
                self.assertIn(wid, chk2["failed_witness_ids"], f"Missed subtle corruption on {wid}")

            # 8. Verify bool-masquerading-as-int and partial-schema omissions are rejected
            type_and_schema_corruptions = [
                (
                    "z_pos_high_glide",
                    "ZPOS_C39_FULL_NONBLOCKTRI_3D_4D_AND_QUADRATIC_NORM_LOCK",
                    {"c39_w19_4d_farkas_max_pos_excess": True},
                    (),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_PREIMAGE_5GRAM_PURE_311_TO_467_AND_3131_SYR2",
                    {"preimage_5gram_syr2_seed": False},
                    (),
                ),
                (
                    "m1_q2_pos",
                    "M1_BALANCED_9BLOCK_SEVEN_PIVOT_ESCAPE",
                    {},
                    ("balanced_9block_eight_pivot_ub",),
                ),
                (
                    "m1_q2_pos",
                    "M1_HET_MULTISPIKE_9BLOCK_NONHENSEL_ESCAPE",
                    {},
                    ("het_multispike_9block_hensel_qmin",),
                ),
                (
                    "z_pos_high_glide",
                    "ZPOS_DYADIC_ALLONES12_WEIGHT13_ESCAPE_AND_MOD2187_MOD6561_STALLS",
                    {},
                    ("dyadic_mod2187_span18_min_tuples",),
                ),
                (
                    "m1_q2_pos",
                    "M1_DP2_34CYCLE_3335432903959477_OVER_267443361963083",
                    {},
                    ("parity_vector",),
                ),
                (
                    "log2_3_convergents",
                    "LAURENT_16X16_T4U4_TROPICAL_2ADIC_3ADIC_AND_12X12_MOD729_RAY_5_34",
                    {"laurent_16x16_t4u4_u1_trop_2adic_17_divides": 1},
                    (),
                ),
            ]
            bad_b3 = copy.deepcopy(base_bank)
            for dom, wid, updates, drop_keys in type_and_schema_corruptions:
                for item in bad_b3["domains"][dom]:
                    if item["witness_id"] == wid:
                        item.update(updates)
                        for dk in drop_keys:
                            item.pop(dk, None)
            bad_p3 = Path(tmpdir) / "corrupt_w20_types_and_partial.json"
            bad_p3.write_text(json.dumps(bad_b3), encoding="utf-8")
            chk3 = verify_witness_bank_ground_truth(bad_p3)
            self.assertFalse(chk3["all_witnesses_ground_truth_verified"])
            for _, wid, _, _ in type_and_schema_corruptions:
                self.assertIn(wid, chk3["failed_witness_ids"], f"Missed type/schema corruption on {wid}")

            # 9. Verify boundary/malformed-type corruptions return False cleanly without uncaught exceptions
            boundary_batches = (
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES12_WEIGHT13_ESCAPE_AND_MOD2187_MOD6561_STALLS", {"core_word": []}),
                    ("z_pos_high_glide", "ZPOS_PREIMAGE_5GRAM_PURE_311_TO_467_AND_3131_SYR2", {"seed": "311"}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND17_1_OVER_7", {"denominator": 0}),
                    ("m1_q2_pos", "M1_HET_MULTISPIKE_9BLOCK_NONHENSEL_ESCAPE", {"het_multispike_9block_params": []}),
                    ("log2_3_convergents", "LAURENT_16X16_T4U4_TROPICAL_2ADIC_3ADIC_AND_12X12_MOD729_RAY_5_34", {"K": -1}),
                ],
                [
                    ("z_pos_high_glide", "ZPOS_DYADIC_ALLONES12_WEIGHT13_ESCAPE_AND_MOD2187_MOD6561_STALLS", {"q_index": -1}),
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND17_1_OVER_7", {"x0": "1/3", "numerator": 1, "denominator": 3}),
                    ("m1_q2_pos", "M1_DP2_34CYCLE_3335432903959477_OVER_267443361963083", {"parity_vector": "bad"}),
                    ("m3_supercritical", "M3_COUSIN_DIAMOND17_7X1_CYCLE5", {"multiplier_q": 2}),
                ],
                [
                    ("m1_q2_pos", "M1_COUSIN_DIAMOND17_1_OVER_7", {"orbit": ["1/0"]}),
                    (
                        "m1_q2_pos",
                        "M1_BALANCED_9BLOCK_SEVEN_PIVOT_ESCAPE",
                        {"balanced_9block_params": [[17, True]] + [[17, 2]] * 7 + [[17, 74]]},
                    ),
                ],
            )
            for idx_bc, batch_bc in enumerate(boundary_batches):
                bad_bc = copy.deepcopy(base_bank)
                for dom, wid, updates in batch_bc:
                    for item in bad_bc["domains"][dom]:
                        if item["witness_id"] == wid:
                            item.update(updates)
                bad_p_bc = Path(tmpdir) / f"corrupt_w20_boundary_{idx_bc}.json"
                bad_p_bc.write_text(json.dumps(bad_bc), encoding="utf-8")
                chk_bc = verify_witness_bank_ground_truth(bad_p_bc)
                self.assertFalse(chk_bc["all_witnesses_ground_truth_verified"])
                for _, wid, updates in batch_bc:
                    self.assertIn(wid, chk_bc["failed_witness_ids"], f"Missing failed ID {wid} on {updates}")

            # 10. Dynamic predicate positive, disjunct, and schema/ground-truth checks
            esc_cw_13 = [1] * 12 + [0] * 44 + [1]
            self.assertTrue(
                _dynamic_pred_len12_prefix_forces_weight14_or_mod2187_mod6561_sub4(
                    "z_pos_high_glide",
                    {
                        "core_word": [1] * 12 + [0] * 9 + [1] + [0] * 38 + [1],
                        "q_index": 0,
                        "allones12_prefix_weight12": 12,
                        "dyadic_mod2187_span18_min_tuples": 5,
                        "dyadic_mod2187_span23_min_tuples": 60,
                        "dyadic_mod6561_span25_min_tuples": 88,
                    },
                )
            )
            self.assertTrue(
                _dynamic_pred_len12_prefix_forces_weight14_or_mod2187_mod6561_sub4(
                    "z_pos_high_glide",
                    {
                        "core_word": esc_cw_13,
                        "q_index": 0,
                        "allones12_prefix_weight12": 12,
                        "dyadic_mod2187_span18_min_tuples": 5,
                        "dyadic_mod2187_span23_min_tuples": 60,
                        "dyadic_mod6561_span25_min_tuples": 128,
                    },
                )
            )
            for bad_m6561 in (True, 17):
                self.assertTrue(
                    _dynamic_pred_len12_prefix_forces_weight14_or_mod2187_mod6561_sub4(
                        "z_pos_high_glide",
                        {
                            "core_word": esc_cw_13,
                            "q_index": 0,
                            "allones12_prefix_weight12": 12,
                            "dyadic_mod2187_span18_min_tuples": 5,
                            "dyadic_mod2187_span23_min_tuples": 60,
                            "dyadic_mod6561_span25_min_tuples": bad_m6561,
                        },
                    )
                )
            self.assertFalse(
                _dynamic_pred_len12_prefix_forces_weight14_or_mod2187_mod6561_sub4(
                    "z_pos_high_glide",
                    {
                        "core_word": esc_cw_13,
                        "q_index": 0,
                        "allones12_prefix_weight12": 12,
                        "dyadic_mod2187_span18_min_tuples": 5,
                        "dyadic_mod2187_span23_min_tuples": 60,
                        "dyadic_mod6561_span25_min_tuples": 88,
                    },
                )
            )
            self.assertTrue(
                _dynamic_pred_balanced_9block_seven_pivot_or_het_nonhensel_brox(
                    "m1_q2_pos",
                    {"balanced_9block_params": [[17, 2]] * 8 + [[17, 10]]},
                )
            )
            for bad_ray_entry in (
                {
                    "W": -5,
                    "K": -34,
                    "laurent_12x12_t4u3_ray_5_34_u17_qu_mod243": 0,
                    "laurent_12x12_t4u3_ray_5_34_u17_qu_mod729": 486,
                },
                {
                    "W": 5,
                    "K": 34,
                    "laurent_12x12_t4u3_ray_5_34_u17_qu_mod243": 0,
                    "laurent_12x12_t4u3_ray_5_34_u17_qu_mod729": 999,
                },
            ):
                self.assertTrue(
                    _dynamic_pred_laurent_12x12_mod243_covers_ray_5_34(
                        "log2_3_convergents", bad_ray_entry
                    )
                )
            self.assertFalse(
                _dynamic_pred_laurent_12x12_mod243_covers_ray_5_34(
                    "log2_3_convergents",
                    {
                        "W": 5,
                        "K": 34,
                        "laurent_12x12_t4u3_ray_5_34_u17_qu_mod243": 0,
                        "laurent_12x12_t4u3_ray_5_34_u17_qu_mod729": 486,
                    },
                )
            )
            self.assertTrue(
                _dynamic_pred_five_gram_and_17var_debruijn_preimage_weight(
                    "z_pos_high_glide",
                    {"seed": 311, "next_compressed": 467, "preimage_5gram_even_sibling": 999},
                )
            )
            self.assertFalse(
                _dynamic_pred_five_gram_and_17var_debruijn_preimage_weight(
                    "z_pos_high_glide",
                    {"seed": 311, "next_compressed": 467, "preimage_5gram_even_sibling": 934},
                )
            )

        # 11. Concrete BigInt leaf check at sub-125 M_0 = 124 (rate 7/26 > 1/4): B=0 (M=124..127), B=1 (M=128, 2 leaves), B=7 (M=150, 128 leaves!)
        for b_bits, m_low in ((0, 124), (0, 125), (0, 127), (1, 128), (7, 150)):
            self.assertGreaterEqual(m_low, 124 + (26 * b_bits) // 7)
            k7 = (b_bits + 6) // 7
            w_low = 7 * k7 + 13
            b0_low = (3**w_low).bit_length()
            delta3_low = next(d_v for d_v in (3, 4, 5, 6) if ((b0_low + 1 + d_v) % 6) in (2, 4))
            a_low = b0_low + delta3_low
            q3_low = ((1 << (a_low + 1)) - 1) // 3
            l_low = m_low - delta3_low
            leaves_w20 = set()
            for mask_low in range(1 << b_bits):
                cur_mod = 3 ** (7 * k7 + 14)
                e_cur = l_low - 1
                r_cur = (q3_low * pow(2, e_cur, cur_mod)) % cur_mod
                top_pos = []
                m_tmp = mask_low
                for _ in range(k7):
                    s_tup = choose_seven_step_ternary_carry_6561(r_cur % 6561, e_cur % 4374, m_tmp & 127)
                    m_tmp >>= 7
                    for s_st in s_tup:
                        e_cur -= s_st
                        r_cur = ((r_cur - pow(2, e_cur, cur_mod)) % cur_mod) // 3
                        cur_mod //= 3
                        top_pos.append(e_cur)
                self.assertEqual(cur_mod, 3**14)
                rhs14_l = (r_cur - (729 * 1085 + 7 * (3**12))) % (3**14)
                k_dl_l = 0 if (rhs14_l % 3) == 1 else 1
                ord_l, mod_l = 2, 3
                for _ in range(1, 14):
                    mod_nl = mod_l * 3
                    for dg_l in (0, 1, 2):
                        if pow(2, k_dl_l + dg_l * ord_l, mod_nl) == (rhs14_l % mod_nl):
                            k_dl_l += dg_l * ord_l
                            break
                    ord_l, mod_l = ord_l * 3, mod_nl
                eb6, eb5, eb4, eb3, eb2, eb1 = choose_bottom_6bit_collision_4782969(k_dl_l)
                self.assertLessEqual(eb1 + 1, e_cur)
                asc_ones = [eb6, eb5, eb4, eb3, eb2, eb1] + list(reversed(top_pos)) + [l_low - 1]
                self.assertEqual(len(asc_ones), w_low - 6)
                c_low = (3 ** (w_low - 6)) * 1085 + sum(
                    (3 ** (w_low - 7 - idx_o)) * (1 << exp_o) for idx_o, exp_o in enumerate(asc_ones)
                )
                num_low = (1 << (l_low + a_low)) - c_low
                self.assertEqual(num_low % (3**w_low), 0)
                y_low = num_low // (3**w_low)
                self.assertGreaterEqual(y_low, 1 << m_low)
                self.assertLess(y_low, 1 << (m_low + 1))
                self.assertEqual(y_low % 512, 507)
                self.assertEqual(y_low % 9, 7)
                leaves_w20.add(y_low)
            self.assertEqual(len(leaves_w20), 1 << b_bits)

        # 12. Alternating-period k-spike all-k & all-m >= 4 (even 2-spike + odd 3-spike) Hensel 3227 * D squeeze
        self.assertEqual(pow((3**29) * 7, -1, 512) * 7, 3227)
        for m_all in range(4, 20):
            k_chk = (m_all - 2) // 2
            tails_m = [(9, 3 * k_chk + 12)] if (m_all % 2 == 0) else [(4, 3), (5, 3 * k_chk + 9)]
            blks_alt = [(5, 3), (7, 3)] * k_chk + tails_m + [(29, 9)]
            self.assertEqual(len(blks_alt), m_all)
            w_tot = sum(b[0] for b in blks_alt)
            k_tot = w_tot + sum(b[1] for b in blks_alt)
            d_alt = (1 << k_tot) - (3**w_tot)
            self.assertGreater(d_alt, 0)
            self.assertEqual(math.gcd(7, d_alt), 1)
            rot_sp = [blks_alt[-1]] + blks_alt[:-1]
            ub_sp = 0
            pk_j = 0
            rw_j = w_tot
            for idx_p in range(1 + 2 * k_chk):
                bw_j, ba_j = rot_sp[idx_p]
                rw_j -= bw_j
                ub_sp += (1 << pk_j) * (3**rw_j) * ((1 << ba_j) - 1)
                pk_j += bw_j + ba_j
            w_tails = sum(t[0] for t in tails_m)
            a_tails = sum(t[1] for t in tails_m)
            rw_j -= w_tails
            self.assertEqual(rw_j, 0)
            ub_sp += (1 << pk_j) * ((1 << a_tails) - 1)
            self.assertLess(4000 * ub_sp, 3227 * d_alt)

        # 13. Memoization, type-tag, and fast-simulation edge cases (deepcopy isolation, mock bypass, bool/float type confusion)
        import collatz_analysis.cs_cegar_redteam as rt_mod
        import collatz_analysis.cs_forest_transfer as cft_mod

        self.assertFalse(cft_mod.is_first_hit_one_pair((), 0))
        self.assertFalse(cft_mod.is_first_hit_one_pair((0,), 0))
        self.assertFalse(cft_mod.is_first_hit_one_pair((1, 0), 0))
        self.assertFalse(cft_mod.is_first_hit_one_pair((0, 1), 0))
        self.assertFalse(cft_mod.is_first_hit_one_pair((1,), 0))
        self.assertTrue(cft_mod.is_first_hit_one_pair((1,), 1))
        self.assertTrue(cft_mod.is_first_hit_one_pair((1,) * 12, 0))
        self.assertFalse(
            cft_mod.is_first_hit_one_pair(cft_mod.trivial_loop_extend_one_pair((1, 1), 0), 0)
        )
        with self.assertRaises(ValueError):
            cft_mod.is_first_hit_one_pair((1,), -1)

        det_1x1 = rt_mod._solve_laurent_2log_interpolation_det(1, 2, 1, 1, 1, 1)
        self.assertEqual(det_1x1["det_int"], 1)
        det_1x1["det_mod_primes"][1_000_000_007] = -999
        self.assertEqual(
            rt_mod._solve_laurent_2log_interpolation_det(1, 2, 1, 1, 1, 1)["det_mod_primes"][
                1_000_000_007
            ],
            1,
        )
        for bad_prec in (True, False, -10, 0, 10, 49):
            with self.assertRaises(ValueError):
                rt_mod._solve_laurent_perturbed_cubic_gap_det(3, 5, 2, 2, 2, 2, prec=bad_prec)  # type: ignore[arg-type]

        # _memoize_pure_dict must strictly separate bool/float/int keys
        _ = rt_mod._solve_beukers_rhin_2d_and_const_elimination(True)
        br_int1 = rt_mod._solve_beukers_rhin_2d_and_const_elimination(1)
        self.assertIs(type(br_int1["degree_n"]), int)
        self.assertEqual(br_int1["degree_n"], 1)
        with self.assertRaises(TypeError):
            rt_mod._solve_beukers_rhin_2d_and_const_elimination(1.0)  # type: ignore[arg-type]

        # Warm witness ground-truth cache must never confuse bool/float with int or miss same-path overwrites
        _ = rt_mod.verify_witness_bank_ground_truth()
        with tempfile.TemporaryDirectory() as tmp_gt_dir:
            same_path = Path(tmp_gt_dir) / "mut_bank.json"
            base_bank = json.loads(rt_mod.default_witness_bank_path().read_text(encoding="utf-8"))
            same_path.write_text(json.dumps(base_bank), encoding="utf-8")
            self.assertTrue(
                rt_mod.verify_witness_bank_ground_truth(same_path)["all_witnesses_ground_truth_verified"]
            )

            # Overwrite same path in-place with float-for-int mutation (`seed = float(seed)`)
            float_bank = copy.deepcopy(base_bank)
            w0_id = float_bank["domains"]["z_pos_high_glide"][0]["witness_id"]
            float_bank["domains"]["z_pos_high_glide"][0]["seed"] = float(
                float_bank["domains"]["z_pos_high_glide"][0]["seed"]
            )
            same_path.write_text(json.dumps(float_bank), encoding="utf-8")
            res_float = rt_mod.verify_witness_bank_ground_truth(same_path)
            self.assertFalse(res_float["all_witnesses_ground_truth_verified"])
            self.assertIn(w0_id, res_float["failed_witness_ids"])

            # Overwrite same path in-place with bool-for-int mutation (`gap_sign: 1 -> True`)
            bool_bank = copy.deepcopy(base_bank)
            conv0_id = bool_bank["domains"]["log2_3_convergents"][0]["witness_id"]
            bool_bank["domains"]["log2_3_convergents"][0]["gap_sign"] = True
            same_path.write_text(json.dumps(bool_bank), encoding="utf-8")
            res_bool = rt_mod.verify_witness_bank_ground_truth(same_path)
            self.assertFalse(res_bool["all_witnesses_ground_truth_verified"])
            self.assertIn(conv0_id, res_bool["failed_witness_ids"])

        # Campaign cache deepcopy isolation & mock.patch callee bypass
        w20_copy_test = rt_mod.run_wave20_whole_space_campaign()
        w20_copy_test["passed"] = False
        w20_copy_test["front_a_full_nonblocktri_quadratic_norm_and_dp2_35cycle_alt_k"][
            "c39_c78_quadratic_norm_and_full_nonblocktri_gt_verified"
        ] = False
        w20_fresh = rt_mod.run_wave20_whole_space_campaign()
        self.assertTrue(w20_fresh["passed"])
        self.assertTrue(
            w20_fresh["front_a_full_nonblocktri_quadratic_norm_and_dp2_35cycle_alt_k"][
                "c39_c78_quadratic_norm_and_full_nonblocktri_gt_verified"
            ]
        )
        with mock.patch.object(
            rt_mod,
            "audit_w20_front_a_full_nonblocktri_quadratic_norm_and_dp2_35cycle_alt_k",
            return_value={
                "c39_c78_quadratic_norm_and_full_nonblocktri_gt_verified": False,
                "simultaneous_full_nonblocktri_3d_4d_farkas_verified": True,
                "dp2_no_1_35_cycles_and_alt_k_spike_exclusions_verified": True,
            },
        ) as m_fa20:
            w20_mocked = rt_mod.run_wave20_whole_space_campaign()
            self.assertTrue(m_fa20.called)
            self.assertFalse(w20_mocked["passed"])
        self.assertTrue(rt_mod.run_wave20_whole_space_campaign()["passed"])

        # Deep internal & cross-module mock.patch bypass on warm caches
        _ = rt_mod.run_wave6_whole_space_campaign()
        with mock.patch.object(
            rt_mod,
            "_solve_laurent_2log_interpolation_det",
            side_effect=RuntimeError("internal-laurent-patched"),
        ) as m_int_det:
            with self.assertRaises(RuntimeError):
                rt_mod.run_wave6_whole_space_campaign()
            self.assertTrue(m_int_det.called)
        self.assertTrue(rt_mod.run_wave6_whole_space_campaign()["passed"])

        _ = rt_mod.audit_w11_front_d_supercritical_dyadic_and_markov_mod162()
        with mock.patch.object(
            cft_mod,
            "is_first_hit_one_pair",
            return_value=False,
        ) as m_xmod_fh:
            a11_patched = rt_mod.audit_w11_front_d_supercritical_dyadic_and_markov_mod162()
            self.assertTrue(m_xmod_fh.called)
            self.assertFalse(a11_patched["first_hit_shift_ge3_and_pow3_ones_verified"])
            gt_patched = rt_mod.verify_witness_bank_ground_truth()
            self.assertFalse(gt_patched["all_witnesses_ground_truth_verified"])
        self.assertTrue(
            rt_mod.audit_w11_front_d_supercritical_dyadic_and_markov_mod162()[
                "first_hit_shift_ge3_and_pow3_ones_verified"
            ]
        )
        self.assertTrue(rt_mod.verify_witness_bank_ground_truth()["all_witnesses_ground_truth_verified"])

    def test_wave20_lean4_zero_custom_axioms_docstring_and_pii_audit(self) -> None:
        import json
        import re
        from collatz_analysis.formal_proofs import (
            ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS,
            verify_lean4_kernel_proofs,
        )

        pkg_dir = Path(__file__).resolve().parent.parent
        res = verify_lean4_kernel_proofs()
        self.assertTrue(res["pure_kernel_verified"])
        self.assertTrue(res["zero_sorry_verified"])
        self.assertTrue(res["zero_warnings_verified"])
        self.assertGreaterEqual(len(res["lean_files"]), 79)
        self.assertGreaterEqual(res["theorems_audited"], 2533)
        self.assertGreaterEqual(res["axiom_free_theorem_count"], 626)
        self.assertTrue(any(Path(p).name == "Wave20WholeSpaceCore.lean" for p in res["lean_files"]))
        self.assertTrue(any(Path(p).name == "Wave20WholeSpace.lean" for p in res["lean_files"]))

        ax_map = res["axioms_by_theorem"]
        w20_theorems = (
            "twosided_c39_c78_quadratic_bilinear_norm_impossibility",
            "simultaneous_d3_and_d4_full_nonblocktri_farkas_locks",
            "leftAnchoredDP2_no_1_to_35_cycles_and_alternating_k_spike_exclusions",
            "laurent_16x16_t4u4_u6_to_9_tropical_2adic_3adic_and_log_zero_horizon",
            "laurent_12x12_t4u3_u10_to_13_and_resonant_mod729_elimination",
            "m_block_alternating_k_spike_multiprime_hensel_brox_and_9block_elimination",
            "binary_five_gram_debruijn_syzygies",
            "eventual_seventeen_var_and_complete_5gram_exp_impossibility",
            "cousin_diamond17_q6_noninteger_avoids_cone18",
            "cousin_diamond17_hensel_inv_and_nat_int_q6_agreement",
            "cousin_diamond17_outside_cones4to18_descent_and_nonreentry",
            "cousin_diamond17_cones4to18_exact_return",
            "cousin_diamond17_global_convergence",
            "cousin_diamond17_fifteen_tier_cascade_and_laurent_impossibility",
            "cousin_diamond17_counter_model_separation",
            "markovShift_mod3188646_bijection_and_mod8192_prefix432_lift",
            "mod2187_span18_span23_and_mod6561_span25_stalls_and_seven_step_macro_cert",
            "dyadic_window_sub125_6bit_collision_rate_7_over_26_exponential_occupancy",
            "wave20_whole_space_master_synthesis",
        )
        for thm in w20_theorems:
            self.assertIn(thm, ax_map)
            self.assertTrue(
                set(ax_map[thm]).issubset(ALLOWED_LEAN4_FOUNDATIONAL_AXIOMS),
                f"Unexpected custom axiom in {thm}: {ax_map[thm]}",
            )

        self.assertEqual(
            ax_map["cousin_diamond17_counter_model_separation"],
            [],
            "Expected [] axioms on cousin_diamond17_counter_model_separation",
        )
        for cf_thm in (
            "twosided_c39_c78_quadratic_bilinear_norm_impossibility",
            "binary_five_gram_debruijn_syzygies",
            "cousin_diamond17_q6_noninteger_avoids_cone18",
            "mod2187_span18_span23_and_mod6561_span25_stalls_and_seven_step_macro_cert",
        ):
            self.assertNotIn(
                "Classical.choice",
                ax_map[cf_thm],
                f"Expected choice-free proof on {cf_thm}: {ax_map[cf_thm]}",
            )

        # Verify zero shell-escape control-byte corruption & zero duplicate imports in Wave 20 Lean modules
        for w20_mod in ("Wave20WholeSpaceCore.lean", "Wave20WholeSpace.lean"):
            mod_path = pkg_dir / "CollatzFormal" / w20_mod
            raw_bytes = mod_path.read_bytes()
            bad_ctrl = [b for b in set(raw_bytes) if b < 32 and b not in (10, 13)]
            self.assertEqual(bad_ctrl, [], f"Control-byte corruption in {w20_mod}: {bad_ctrl}")
            import_lines = [
                ln.strip()
                for ln in mod_path.read_text(encoding="utf-8").splitlines()
                if ln.strip().startswith("import ")
            ]
            self.assertEqual(
                len(import_lines),
                len(set(import_lines)),
                f"Duplicate import lines in {w20_mod}: {import_lines}",
            )

        w20_src = (
            (pkg_dir / "CollatzFormal/Wave20WholeSpaceCore.lean").read_text(encoding="utf-8")
            + "\n"
            + (pkg_dir / "CollatzFormal/Wave20WholeSpace.lean").read_text(encoding="utf-8")
        )
        self.assertIsNone(re.search(r"->\s*True\s*:=", w20_src))
        self.assertIsNone(re.search(r"fun\s+(?:_\s+)+=>\s*trivial\b", w20_src))
        single_doc_pat = re.compile(
            r"(?:set_option[^\n]+\n\s*)*/--((?:(?!-/).)*?)-/\s*(?:set_option[^\n]+\n\s*)*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b",
            flags=re.S,
        )
        doc_matches = single_doc_pat.findall(w20_src)
        public_doc_matches = [m for m in doc_matches if not m[1].strip()]
        self.assertEqual(len(public_doc_matches), 19)
        for doc, priv_kw, thm_name in doc_matches:
            if priv_kw.strip():
                self.assertNotIn("Theorem ", doc, f"Public Theorem docstring attached to private {thm_name}")
            else:
                self.assertIn(thm_name, ax_map, f"Unaudited theorem docstring on {thm_name}")
                m_hdr = re.search(r"Theorem\s+[A-Za-z0-9.']+\s*\(`([A-Za-z0-9_']+)`", doc)
                self.assertIsNotNone(m_hdr, f"Missing Theorem (`name`) header on {thm_name}")
                assert m_hdr is not None
                self.assertEqual(m_hdr.group(1), thm_name, f"Mismatched docstring header on {thm_name}")
                if "`[]` axioms" in doc:
                    self.assertEqual(ax_map[thm_name], [], f"False []-axiom docstring on {thm_name}")
                if "choice-free" in doc:
                    self.assertNotIn("Classical.choice", ax_map[thm_name], f"False choice-free docstring on {thm_name}")

        axfree_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(`\[\]`\s*axioms", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*`\[\]`\s*axioms\s*\]", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*`\[\]`\s*axioms", flags=re.I),
        )
        choice_free_claim_pats = (
            re.compile(r"`([A-Za-z0-9_']+)`\s*\(\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*\[\s*choice-free\b", flags=re.I),
            re.compile(r"`([A-Za-z0-9_']+)`\s*,\s*choice-free\b", flags=re.I),
        )
        for doc_rel in (
            "CollatzFormal/Wave20WholeSpaceCore.lean",
            "CollatzFormal/Wave20WholeSpace.lean",
            "PROOF_SPACE_LEDGER.md",
            "MATHEMATICAL_FINDINGS.md",
            "README.md",
            "witness_bank.json",
        ):
            doc_txt = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for pat in axfree_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertEqual(
                        ax_map.get(thm_ref),
                        [],
                        f"False []-axiom claim in {doc_rel} on {thm_ref}: {ax_map.get(thm_ref)}",
                    )
            for pat in choice_free_claim_pats:
                for thm_ref in pat.findall(doc_txt):
                    self.assertIn(thm_ref, ax_map, f"Unknown choice-free theorem ref {thm_ref} in {doc_rel}")
                    self.assertNotIn(
                        "Classical.choice",
                        ax_map[thm_ref],
                        f"False choice-free claim in {doc_rel} on {thm_ref}: {ax_map[thm_ref]}",
                    )
        self.assertNotIn("(`[]` Axioms)", w20_src)

        # Verify all Wave-20 Lean declaration identifiers cited in docs/JSON actually exist as PUBLIC declarations in CollatzFormal/*.lean
        pub_lean_decl_pat = re.compile(
            r"^(?:protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_']+)",
            flags=re.M,
        )
        pub_lean_decls = {
            m_d.group(1)
            for lf in (pkg_dir / "CollatzFormal").glob("*.lean")
            for m_d in pub_lean_decl_pat.finditer(lf.read_text(encoding="utf-8"))
        }
        py_decl_pat = re.compile(r"^def\s+([A-Za-z0-9_]+)\s*\(", flags=re.M)
        py_decls = {
            m_p.group(1)
            for pf in pkg_dir.glob("*.py")
            for m_p in py_decl_pat.finditer(pf.read_text(encoding="utf-8"))
        }
        self.assertIn("fullNonBlockTriMat3DC39", pub_lean_decls)
        self.assertIn("fullNonBlockTriMat4DC39", pub_lean_decls)
        self.assertIn("chooseSevenStepTernaryCarry6561", pub_lean_decls)
        self.assertIn("allMAltMultiSpikeBlocks", pub_lean_decls)
        for idx_5g in range(32):
            self.assertIn(f"binaryFiveGram{idx_5g:05b}", pub_lean_decls)
        wb_json = json.loads((pkg_dir / "witness_bank.json").read_text(encoding="utf-8"))
        all_hyp_ids = {h["hypothesis_id"] for h in wb_json["falsified_hypotheses"]}
        for doc_rel in ("PROOF_SPACE_LEDGER.md", "MATHEMATICAL_FINDINGS.md", "README.md", "witness_bank.json"):
            doc_t = (pkg_dir / doc_rel).read_text(encoding="utf-8")
            for tick in set(re.findall(r"`([A-Za-z_][A-Za-z0-9_']*)`", doc_t)):
                if tick.startswith("T_diamond") or tick in py_decls:
                    continue
                if re.fullmatch(r"W20_H\d+", tick):
                    self.assertTrue(
                        any(hid.startswith(tick + "_") for hid in all_hyp_ids),
                        f"Unknown short Wave 20 hypothesis tag {tick!r} in {doc_rel}",
                    )
                    continue
                if tick.startswith("W20_H"):
                    self.assertIn(
                        tick,
                        all_hyp_ids,
                        f"Unknown Wave 20 hypothesis ID {tick!r} in {doc_rel}",
                    )
                    continue
                if any(
                    kw in tick
                    for kw in (
                        "fullNonBlockTri",
                        "nonblocktri",
                        "farkas_locks",
                        "diamond17",
                        "Diamond17",
                        "3188646",
                        "4782969",
                        "SevenStepTernaryCarry",
                        "FiveGram",
                        "five_gram",
                        "seventeen_var",
                        "bilinQuadNorm",
                        "quadratic_bilinear_norm",
                        "alternating_k_spike",
                        "allMAltMultiSpike",
                        "u6_to_9",
                        "u10_to_13",
                        "span18_span23",
                        "sub125_6bit",
                        "wave20_whole_space",
                        "_w20",
                        "W20",
                    )
                ):
                    self.assertIn(
                        tick,
                        pub_lean_decls,
                        f"Dangling or private Lean identifier {tick!r} in {doc_rel}",
                    )

        # Verify all witness IDs cited across Lean, Markdown, JSON, and non-test Python files exist in witness_bank.json
        all_witness_ids = {
            entry["witness_id"]
            for dom_entries in wb_json["domains"].values()
            for entry in dom_entries
        }
        witness_ref_pat = re.compile(
            r"\b((?:BEUKERS|CONV|COPRIME|LAURENT|M1|M2|M3|PADE|RECIPROCITY|ZPOS)_[A-Z0-9_]{5,})\b"
        )
        for chk_path in (
            *(pkg_dir / "CollatzFormal").glob("*.lean"),
            pkg_dir / "PROOF_SPACE_LEDGER.md",
            pkg_dir / "MATHEMATICAL_FINDINGS.md",
            pkg_dir / "README.md",
            pkg_dir / "witness_bank.json",
            pkg_dir / "cs_cegar_redteam.py",
        ):
            chk_txt = chk_path.read_text(encoding="utf-8")
            for wid_ref in set(witness_ref_pat.findall(chk_txt)):
                self.assertIn(
                    wid_ref,
                    all_witness_ids,
                    f"Dangling witness ID {wid_ref!r} in {chk_path.name}",
                )

        # Repo-wide zero-PII / machine-path hygiene scan across tracked source & docs
        forbidden_tokens = (
            "Us" + "ers" + "\\",
            "Us" + "ers/",
            "/" + "home" + "/",
            "C:" + "\\",
            "C:" + "/",
        )
        for path in sorted(pkg_dir.rglob("*")):
            if ".lake" in path.parts or "__pycache__" in path.parts or path.is_dir():
                continue
            if path.suffix in {".py", ".lean", ".md", ".json", ".c"}:
                txt = path.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, f"Forbidden path token {tok!r} in {path.name}")

    def test_cli_summary_includes_wave20_loop_and_exit_gate(self) -> None:
        import contextlib
        import io
        from unittest import mock
        from collatz_analysis.cli import main as cli_main

        rc_sum, out = _get_cached_cli_summary_dp50(cli_main)
        self.assertEqual(rc_sum, 0)
        self.assertIn("[Wave 20 Whole-Space Proof Loop]", out)
        self.assertIn("A=True, B=True", out)
        self.assertIn("C=True, T_diamond17=True, D=True", out)
        self.assertLess(
            out.index("[Wave 19 Whole-Space Proof Loop]"),
            out.index("[Wave 20 Whole-Space Proof Loop]"),
        )
        self.assertLess(
            out.index("[Wave 20 Whole-Space Proof Loop]"),
            out.index("[Lean 4 Kernel Verification]"),
        )

        failed_w20 = {
            "passed": False,
            "verdict": "FALSIFIED",
            "universality_gate_passed": True,
            "witness_bank_total_entries": 167,
            "witness_bank_falsified_count": 72,
            "witness_bank_ground_truth_verified": True,
            "front_a_full_nonblocktri_quadratic_norm_and_dp2_35cycle_alt_k": {
                "c39_c78_quadratic_norm_and_full_nonblocktri_gt_verified": True,
                "simultaneous_full_nonblocktri_3d_4d_farkas_verified": False,
                "dp2_no_1_35_cycles_and_alt_k_spike_exclusions_verified": True,
            },
            "front_b_16x16_u9_tropical_12x12_u13_mod729_and_alt_brox": {
                "laurent_16x16_t4u4_u6_to_9_and_tropical_2adic_3adic_verified": False,
                "laurent_12x12_t4u3_u10_to_13_and_resonant_mod729_verified": True,
                "alt_k_spike_multiprime_hensel_brox_and_9block_verified": True,
            },
            "front_c_complete_5gram_debruijn_exp_and_diamond17": {
                "five_gram_debruijn_syzygies_and_16_periodic_families_verified": False,
                "cousin_diamond17_outside_cones4to18_descent_verified": True,
                "cousin_diamond17_cone18_15tier_cascade_verified": False,
                "cousin_diamond17_hensel_inv_and_int_q6_verified": True,
                "cousin_diamond17_countermodels_verified": True,
            },
            "front_d_markov_mod3188646_and_sub125_rate_7_over_26_exponential_occupancy": {
                "markov_mod3188646_and_mod8192_prefix432_lift_verified": False,
                "all216_len12_escapes_verified": True,
                "mod2187_and_mod6561_stalls_verified": True,
                "sub125_6bit_collision_rate_7_over_26_exponential_occupancy_verified": True,
                "sub125_min_m0": 124,
                "sub125_rate_num": 7,
                "sub125_rate_den": 26,
            },
        }
        buf_fail = io.StringIO()
        with mock.patch(
            "collatz_analysis.cs_cegar_redteam.run_wave20_whole_space_campaign",
            return_value=failed_w20,
        ), mock.patch(
            "collatz_analysis.cli.verify_lean4_kernel_proofs",
            return_value={"lean_available": False, "static_hygiene_clean": True},
        ), _fast_unrelated_cli_theorems(), contextlib.redirect_stdout(buf_fail):
            rc_fail = cli_main(["--summary", "--dp-depth", "10"])
        self.assertEqual(rc_fail, 1)
        self.assertIn("A=False, B=False", buf_fail.getvalue())
        self.assertIn("C=False, T_diamond17=False, D=False", buf_fail.getvalue())


if __name__ == "__main__":
    unittest.main()
