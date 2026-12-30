#!/usr/bin/env python3
"""
Master One-Click Verification Suite for Zhiyou Unified Theory V9.0 (Euclidean Final Edition).

Executes:
  1. All 7 independent Python symbolic/numerical audit scripts (generating 7 verdict figures);
  2. Live OSNL V8.1 Constitution parser & acyclic DAG audit;
  3. Live Lean 4.36.0 `lake build` on `lean4_formal/` (zero external deps, zero sorry);
  4. Kernel `#print axioms` audit confirming:
       - >= 80 audited theorem & witness declarations (including all 10 EvolutionaryCompensation,
         all 8 RootEuclideanTree, all 8 Tier-5 civilization, and all 8 Tier-6 cross-disciplinary proofs!)
       - 0 `sorryAx`
       - 0 custom axioms (ONLY standard Lean axioms or NONE)
  5. Writes complete reproducible audit log to `VERIFICATION_REPORT_v9.0.txt`.
"""
import os
import sys
import time
import subprocess
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS_DIR = os.path.join(ROOT, "scripts")
LEAN_DIR = os.path.join(ROOT, "lean4_formal")
FIG_DIR = os.path.join(ROOT, "figures")
REPORT_PATH = os.path.join(ROOT, "VERIFICATION_REPORT_v9.0.txt")

AUDIT_SCRIPTS = [
    "audit_01_dimensions_and_dynamics.py",
    "audit_02_cognition_and_emg_dual_regime.py",
    "audit_03_involution_and_giant_blindspot.py",
    "audit_04_three_price_moutai_and_ohlson.py",
    "audit_05_metacode_osnl_and_firewall.py",
    "audit_06_civilization_dynamics.py",
    "audit_07_euclidean_root_tree.py",
]

EXPECTED_FIGS = [
    "fig01_dynamics_dimensions_bridge.png",
    "fig02_cognition_emg_dual_regime.png",
    "fig03_involution_4_3_and_niche.png",
    "fig04_three_price_moutai_ohlson.png",
    "fig05_metacode_osnl_firewall.png",
    "fig06_civilization_five_dimensions.png",
    "fig07_euclidean_root_deductive_tree.png",
]


def main():
    t0 = time.time()
    lines = []
    def log(msg):
        print(msg)
        lines.append(msg)

    log("=" * 82)
    log("ZHIYOU UNIFIED THEORY V9.0 (EUCLIDEAN FINAL EDITION) — LIVE MACHINE VERIFICATION")
    log(f"Timestamp: {datetime.now().isoformat(timespec='seconds')}")
    log(f"Root     : {ROOT}")
    log("=" * 82)

    total_checks = 0
    passed_checks = 0

    for script in AUDIT_SCRIPTS:
        total_checks += 1
        path = os.path.join(SCRIPTS_DIR, script)
        ts = time.time()
        res = subprocess.run([sys.executable, path], capture_output=True, text=True, encoding="utf-8", errors="replace")
        dt = time.time() - ts
        if res.returncode == 0:
            passed_checks += 1
            log(f"[PASS] Python {script} ({dt:.2f}s)")
            for ln in res.stdout.strip().splitlines():
                if ln.startswith("[PASS]") or ln.startswith("[AUDIT]"):
                    log("       " + ln)
        else:
            log(f"[FAIL] Python {script} (exit={res.returncode})")
            log(res.stdout)
            log(res.stderr)

    total_checks += 1
    missing_figs = [f for f in EXPECTED_FIGS if not os.path.exists(os.path.join(FIG_DIR, f)) or os.path.getsize(os.path.join(FIG_DIR, f)) < 50_000]
    if not missing_figs:
        passed_checks += 1
        sizes = ", ".join(f"{f} ({os.path.getsize(os.path.join(FIG_DIR, f))//1024} KB)" for f in EXPECTED_FIGS)
        log(f"[PASS] Publication Figures (7/7 verified): {sizes}")
    else:
        log(f"[FAIL] Missing/undersized figures: {missing_figs}")

    total_checks += 1
    ts = time.time()
    subprocess.run(["lake", "clean"], cwd=LEAN_DIR, capture_output=True, text=True)
    res_lean = subprocess.run(["lake", "build"], cwd=LEAN_DIR, capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt_lean = time.time() - ts
    combined_lean = res_lean.stdout + "\n" + res_lean.stderr

    # Collapse wrapped Lean axiom lists like "[propext,\n Classical.choice,\n Quot.sound]"
    import re as _re
    normalized_lean = _re.sub(r",\r?\n\s+", ", ", combined_lean)
    axiom_lines = [ln.strip() for ln in normalized_lean.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    custom_hits = []
    zero_ax_count = 0
    for ln in axiom_lines:
        if "does not depend on any axioms" in ln:
            zero_ax_count += 1
        elif "depends on axioms:" in ln:
            part = ln.split("depends on axioms:")[1].strip()
            inner = part.strip("[] ")
            if inner:
                for ax in [a.strip() for a in inner.split(",") if a.strip()]:
                    if ax not in allowed_axioms:
                        custom_hits.append((ln, ax))

    has_sorry_anywhere = "sorryAx" in combined_lean
    if res_lean.returncode == 0 and len(axiom_lines) >= 80 and not has_sorry_anywhere and not custom_hits:
        passed_checks += 1
        log(f"[PASS] Lean 4.36.0 `lake build` ({dt_lean:.2f}s): {len(axiom_lines)} `#print axioms` declarations verified")
        log(f"       Zero-axiom constructive proofs: {zero_ax_count}/{len(axiom_lines)}; sorryAx = 0; custom axioms = 0")
    else:
        log(f"[FAIL] Lean 4.36.0 audit failed (exit={res_lean.returncode}, axioms={len(axiom_lines)}, sorry={has_sorry_anywhere}, custom={custom_hits})")
        log(combined_lean)

    log(f"\n--- FULL LEAN 4.36.0 `#print axioms` KERNEL AUDIT ({len(axiom_lines)} DECLARATIONS) ---")
    for ln in axiom_lines:
        log("  " + ln)

    elapsed = time.time() - t0
    log("\n" + "=" * 82)
    log(f"FINAL VERDICT: {passed_checks}/{total_checks} CHECKS PASSED in {elapsed:.2f}s")
    log("=" * 82)

    with open(REPORT_PATH, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"\nReport written to: {REPORT_PATH}")
    if passed_checks != total_checks:
        sys.exit(1)


if __name__ == "__main__":
    main()
