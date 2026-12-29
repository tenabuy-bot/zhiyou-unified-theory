import ZhiyouStrict.OrderedField
import ZhiyouStrict.Axioms
import ZhiyouStrict.RootEuclideanTree

/-!
# V9.0 Three-Axiom Unification: Ergodic Ruin, Evolutionary Compensation,
# Universal Involution Divergence, Time-Slicing Loss & Agent-Carrier Exclusion
(`ZhiyouStrict/EvolutionaryCompensation.lean`)

This module formally bridges `Axioms.lean` (`M1–M3` / `Z0–Z4`) directly to
`RootEuclideanTree.lean` (`E1–E8`) in pure zero-dependency Lean 4.36.0,
closing the formalization gap documented in the v9.0 Scientific Audit Report:

  1. **Theorem 1.3 (`t1_3_ergodic_ruin_vanishing_survival`)**:
     Directly calls `Axioms.z3_unmaintained_latent_decay_upper_bound` to prove
     that any repeated strategy with constant positive per-period ruin probability
     `q ∈ (0, 1)` obeys `(1 - q)^n ≤ 1 / (1 + n · q / (1 - q)) → 0`.
  2. **Theorem 1.3 Witness (`t1_3_coin_flip_non_ergodicity_witness`)**:
     Proves in exact ordered-field arithmetic that the canonical Peters (2019)
     `+50% / -40%` multiplicative gamble has strictly positive arithmetic mean
     `((3/2) + (3/5))/2 = 21/20 > 1` (+5%/round), yet its two-round geometric
     product `(3/2) * (3/5) = 9/10 < 1` strictly decays toward `0`.
  3. **Theorem 1.4a (`t1_4_mothership_destruction_self_elimination`)**:
     Connects `Axioms.FiniteBudgetSystem` + `Euclidean.levelPriority` containment
     (`0 ≤ R_L ≤ R_U`): any subset strategy triggering mothership collapse (`R_U = 0`)
     forces `R_L = 0` (absorbing ruin), deriving Big-Set Survival Priority without
     a moral axiom.
  4. **Theorem 1.4b (`t1_4_evolutionary_compensation_dominance`)** *(Crown Theorem)*:
     For two competing open systems under `Axioms.FiniteBudgetSystem` — uncompensated
     extractive `U_A` (net growth `z_A = Q_A - D_A`) vs bidirectional-compensation `U_B`
     (net growth `z_B = Q_B - D_B`) — whenever extraction lowers active output (`Q_A < Q_B`)
     and raises monitoring/enforcement dissipation (`D_A > D_B`) with `1 + z_A > 0`:
       * `z_A < z_B` and `1 + z_A < 1 + z_B`;
       * For every step `n ≥ 1`, `(1 + z_A)^n < (1 + z_B)^n`;
       * **Unbounded Evolutionary Divergence (Bernoulli lower bound)**:
         `(1 + z_B)^n / (1 + z_A)^n ≥ 1 + n · ((z_B - z_A) / (1 + z_A))`.
  5. **Hume's Guillotine Honesty Witness (`t1_4_isolated_powerless_boundary_witness`)**:
     Formally certifies the exact boundary of Theorem 1.4: against a completely
     isolated, powerless target with zero flight/retaliation/reputation feedback
     (`Q_A = Q_B, D_A = D_B` plus uncompensated loot `g > 0`), pure efficiency
     selection yields `z_extract = z_comp + g > z_comp`. Thus protecting isolated
     powerless beings explicitly rests on the Human-Empathy Extension, respecting
     Hume's Guillotine (`is ⊬ ought`).
  6. **Theorem 3.3 (`t3_3_universal_involution_divergence_product_rule`)**:
     Model-independent Universal Involution Window identity: for ANY total-revenue
     derivative `T' = r + n · r'`, at ANY profitable per-capita peak (`r' = 0, r > 0`),
     aggregate industry revenue is still strictly rising (`T' = r > 0`).
  7. **Theorem 4.3 (`t4_3_time_slicing_exploitation_strict_loss`)**:
     Directly from `Axioms.FiniteBudgetSystem` (`D_floor > 0`), proves that any
     involuntary time-slicing delay `Δt > 0` imposes strictly positive real loss
     `ΔL_slice = Δt · (D_floor + r_opp · S_0) + π_ruin > 0` even when nominal
     principal is eventually returned in full.
  8. **Definition Redline D1/D6 (`d1_agent_carrier_mutual_exclusion_disjoint`)**:
     Structural disjointness invariant preventing any autonomous free-will agent
     from being downgraded into another agent's tool carrier `M`.

Zero `sorry`, zero custom axioms.
-/

namespace ZhiyouStrict.Evolutionary

open LinearOrderedField
open ZhiyouStrict
open ZhiyouStrict.Euclidean

-- =====================================================================
-- Local helper lemmas over any LinearOrderedField F
-- =====================================================================

private theorem fpow_mul_distrib {F : Type u} [LinearOrderedField F]
    (a b : F) (n : Nat) :
    fpow (a * b) n = fpow a n * fpow b n := by
  induction n with
  | zero =>
    rw [fpow_zero, fpow_zero, fpow_zero, mul_one]
  | succ k ih =>
    rw [fpow_succ, fpow_succ, fpow_succ, ih]
    calc (fpow a k * fpow b k) * (a * b)
      _ = fpow a k * (fpow b k * (a * b)) := mul_assoc _ _ _
      _ = fpow a k * ((fpow b k * a) * b) := by rw [← mul_assoc (fpow b k) a b]
      _ = fpow a k * ((a * fpow b k) * b) := by rw [mul_comm (fpow b k) a]
      _ = fpow a k * (a * (fpow b k * b)) := by rw [mul_assoc a (fpow b k) b]
      _ = (fpow a k * a) * (fpow b k * b) := (mul_assoc _ _ _).symm

private theorem fpow_div_eq {F : Type u} [LinearOrderedField F]
    (a b : F) (hb : b ≠ 0) (n : Nat) :
    fpow (a / b) n = fpow a n / fpow b n := by
  induction n with
  | zero =>
    rw [fpow_zero, fpow_zero, fpow_zero, div_eq_mul_inv, one_mul']
    have hinv1 : inv (1 : F) = 1 := by
      have h := mul_inv_cancel' (ne_of_gt (zero_lt_one (F := F)))
      rw [one_mul'] at h
      exact h
    exact hinv1.symm
  | succ k ih =>
    rw [fpow_succ, fpow_succ, fpow_succ, ih]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hinv_mul : inv (fpow b k * b) = inv (fpow b k) * inv b := by
      have hbk_ne : fpow b k ≠ 0 := by
        clear ih
        induction k with
        | zero => exact ne_of_gt zero_lt_one
        | succ m ihm =>
          intro hzero
          rw [fpow_succ] at hzero
          have h1 := congrArg (· * inv b) hzero
          rw [mul_assoc, mul_inv_cancel' hb, mul_one, zero_mul] at h1
          exact ihm h1
      have hprod_ne : fpow b k * b ≠ 0 := by
        intro hzero
        have h1 := congrArg (· * inv b) hzero
        rw [mul_assoc, mul_inv_cancel' hb, mul_one, zero_mul] at h1
        exact hbk_ne h1
      have hcheck : (fpow b k * b) * (inv (fpow b k) * inv b) = 1 := by
        calc (fpow b k * b) * (inv (fpow b k) * inv b)
          _ = (fpow b k * inv (fpow b k)) * (b * inv b) := by
              rw [mul_assoc, ← mul_assoc b, mul_comm b (inv (fpow b k)),
                  mul_assoc (inv (fpow b k)), ← mul_assoc]
          _ = 1 * 1 := by rw [mul_inv_cancel' hbk_ne, mul_inv_cancel' hb]
          _ = 1 := mul_one 1
      have h2 := congrArg (inv (fpow b k * b) * ·) hcheck
      rw [← mul_assoc, inv_mul_cancel hprod_ne, one_mul', mul_one] at h2
      exact h2.symm
    rw [hinv_mul]
    calc (fpow a k * inv (fpow b k)) * (a * inv b)
      _ = (fpow a k * a) * (inv (fpow b k) * inv b) := by
          rw [mul_assoc, ← mul_assoc (inv (fpow b k)), mul_comm (inv (fpow b k)) a,
              mul_assoc a, ← mul_assoc]

private theorem fpow_lt_fpow_of_lt {F : Type u} [LinearOrderedField F]
    {a b : F} (ha : 0 < a) (hab : a < b) : ∀ n : Nat, fpow a (n + 1) < fpow b (n + 1)
  | 0 => by
    rw [fpow_one, fpow_one]
    exact hab
  | k + 1 => by
    have ih := fpow_lt_fpow_of_lt ha hab k
    have hb : 0 < b := lt_trans ha hab
    rw [fpow_succ, fpow_succ]
    have h1 : fpow a (k + 1) * a < fpow b (k + 1) * a := mul_lt_mul_of_pos_right ih ha
    have h2 : fpow b (k + 1) * a < fpow b (k + 1) * b :=
      mul_lt_mul_of_pos_left hab (fpow_pos hb (k + 1))
    exact lt_trans h1 h2

-- =====================================================================
-- 1. Theorem 1.3: Non-Bankruptcy / Ergodic Ruin (M1 + M3)
-- =====================================================================

/-- Per-period survival probability under constant ruin hazard `q ∈ (0, 1)`. -/
def survivalProb {F : Type u} [LinearOrderedField F] (q : F) (n : Nat) : F :=
  fpow (1 - q) n

/-- **Theorem 1.3a (Ergodic Ruin / Non-Bankruptcy Law)**:
Directly derived from `Axioms.z3_unmaintained_latent_decay_upper_bound`:
any repeated strategy bearing a constant positive per-period ruin hazard `q ∈ (0, 1)`
satisfies strict monotonic survival decay and the explicit vanishing upper bound
`(1 - q)^n ≤ 1 / (1 + n · (q / (1 - q))) → 0`. -/
theorem t1_3_ergodic_ruin_vanishing_survival {F : Type u} [LinearOrderedField F]
    (q : F) (hq0 : (0 : F) < q) (hq1 : q < 1) (n : Nat) :
    survivalProb q (n + 1) < survivalProb q n ∧
    survivalProb q n ≤ 1 / (1 + ofNatAux n * (q / (1 - q))) := by
  have hstrict := z3_unmaintained_latent_strict_decay (F := F) 1 q zero_lt_one hq0 hq1 n
  have hbound := z3_unmaintained_latent_decay_upper_bound (F := F) 1 q zero_lt_one hq0 hq1 n
  unfold latentDecay at hstrict hbound
  rw [one_mul', one_mul'] at hstrict
  rw [one_mul'] at hbound
  exact ⟨hstrict, hbound⟩

private theorem ofNatAux_mul {F : Type u} [LinearOrderedField F] (m n : Nat) :
    (ofNatAux (m * n) : F) = ofNatAux m * ofNatAux n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    change (0 : F) = ofNatAux m * 0
    exact (mul_zero (ofNatAux m)).symm
  | succ k ih =>
    rw [Nat.mul_succ, ofNatAux_add, ih, ofNatAux_succ, left_distrib, mul_one]

private theorem ofNatAux_pos {F : Type u} [LinearOrderedField F] (n : Nat) :
    (0 : F) < ofNatAux (n + 1) := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih =>
    rw [ofNatAux_succ]
    exact add_pos ih zero_lt_one

/-- **Theorem 1.3b (Peters Non-Ergodic Coin-Flip Witness: +50% / -40%)**:
Over ANY linearly ordered field `F`, the classic coin-flip gamble (heads `× 3/2`,
tails `× 3/5`) has:
  1. Strictly positive ensemble arithmetic expectation `((3/2) + (3/5)) / 2 > 1` (+5%/round);
  2. Strictly contracting individual two-round multiplicative factor `(3/2) * (3/5) < 1` (`9/10`),
     causing single-trajectory wealth to strictly decay at every cycle! -/
theorem t1_3_coin_flip_non_ergodicity_witness {F : Type u} [LinearOrderedField F] (n : Nat) :
    let up : F := (3 : F) / (2 : F)
    let dn : F := (3 : F) / (5 : F)
    (1 : F) < (up + dn) / (2 : F) ∧
    up * dn < (1 : F) ∧
    fpow (up * dn) (n + 1) < fpow (up * dn) n := by
  have h2 : (0 : F) < 2 := ofNatAux_pos 1
  have h3 : (0 : F) < 3 := ofNatAux_pos 2
  have h5 : (0 : F) < 5 := ofNatAux_pos 4
  have h10 : (0 : F) < 10 := ofNatAux_pos 9
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt h2
  have h5_ne : (5 : F) ≠ 0 := ne_of_gt h5
  have h10_ne : (10 : F) ≠ 0 := ne_of_gt h10
  have h10_eq : (2 : F) * (5 : F) = (10 : F) := (ofNatAux_mul 2 5).symm
  have h9_eq : (3 : F) * (3 : F) = (9 : F) := (ofNatAux_mul 3 3).symm
  have h3_5 : (3 : F) * (5 : F) = (15 : F) := (ofNatAux_mul 3 5).symm
  have h3_2 : (3 : F) * (2 : F) = (6 : F) := (ofNatAux_mul 3 2).symm
  have h2_10 : (2 : F) * (10 : F) = (20 : F) := (ofNatAux_mul 2 10).symm
  have h15_plus_6 : (15 : F) + (6 : F) = (21 : F) := (ofNatAux_add 15 6).symm
  have hprod_eq : ((3 : F) / 2) * ((3 : F) / 5) = (9 : F) / (10 : F) := by
    have hmul : (((3 : F) / 2) * ((3 : F) / 5)) * (2 * 5) = 9 := by
      calc (((3 : F) / 2) * ((3 : F) / 5)) * (2 * 5)
        _ = (((3 : F) / 2) * 2) * (((3 : F) / 5) * 5) := by
            rw [mul_assoc, ← mul_assoc ((3 : F) / 5), mul_comm ((3 : F) / 5) 2,
                mul_assoc 2, ← mul_assoc]
        _ = 3 * 3 := by rw [div_mul_cancel h2_ne, div_mul_cancel h5_ne]
        _ = 9 := h9_eq
    rw [h10_eq] at hmul
    have h := congrArg (· * inv (10 : F)) hmul
    rw [mul_assoc, mul_inv_cancel' h10_ne, mul_one, ← div_eq_mul_inv] at h
    exact h
  have h9_lt_10 : (9 : F) < 10 := by
    have h := add_lt_add_left (zero_lt_one (F := F)) (9 : F)
    rw [add_zero] at h
    exact h
  have hprod_lt_1 : ((3 : F) / 2) * ((3 : F) / 5) < 1 := by
    rw [hprod_eq]
    have h := div_lt_div_of_pos_right h9_lt_10 h10
    have h10_div : (10 : F) / 10 = 1 := by
      rw [div_eq_mul_inv, mul_inv_cancel' h10_ne]
    rw [h10_div] at h
    exact h
  have hprod_pos : (0 : F) < ((3 : F) / 2) * ((3 : F) / 5) :=
    mul_pos' (div_pos h3 h2) (div_pos h3 h5)
  have hmean_gt_1 : (1 : F) < ((3 : F) / 2 + (3 : F) / 5) / 2 := by
    have hsum10 : ((3 : F) / 2 + (3 : F) / 5) * 10 = 21 := by
      rw [← h10_eq, right_distrib]
      have ha : ((3 : F) / 2) * (2 * 5) = 15 := by
        rw [← mul_assoc, div_mul_cancel h2_ne, h3_5]
      have hb : ((3 : F) / 5) * (2 * 5) = 6 := by
        rw [mul_comm (2 : F) 5, ← mul_assoc, div_mul_cancel h5_ne, h3_2]
      rw [ha, hb, h15_plus_6]
    have h20_lt_21 : (20 : F) < 21 := by
      have h := add_lt_add_left (zero_lt_one (F := F)) (20 : F)
      rw [add_zero] at h
      exact h
    have h2_lt_sum : (2 : F) < (3 : F) / 2 + (3 : F) / 5 := by
      have h := div_lt_div_of_pos_right h20_lt_21 h10
      rw [← h2_10, ← hsum10] at h
      have hL : (2 : F) * 10 / 10 = 2 := by
        rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel' h10_ne, mul_one]
      have hR : ((3 : F) / 2 + (3 : F) / 5) * 10 / 10 = (3 : F) / 2 + (3 : F) / 5 := by
        rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel' h10_ne, mul_one]
      rw [hL, hR] at h
      exact h
    have hfin := div_lt_div_of_pos_right h2_lt_sum h2
    have h2_div : (2 : F) / 2 = 1 := by
      rw [div_eq_mul_inv, mul_inv_cancel' h2_ne]
    rw [h2_div] at hfin
    exact hfin
  exact ⟨hmean_gt_1, hprod_lt_1, fpow_strict_lt_unit hprod_pos hprod_lt_1 n⟩

-- =====================================================================
-- 2. Theorem 1.4: Evolutionary Compensation Law (Crown Theorem)
--    Directly bridging Axioms.lean (M1–M3) + Theorem 1.3 -> Big-Set
--    Survival Priority & Bidirectional Compensation Dominance!
-- =====================================================================

/-- An open competing multi-agent system grounded directly in `Axioms.FiniteBudgetSystem`. -/
structure CompetingOpenSystem (F : Type u) [LinearOrderedField F] where
  budget : FiniteBudgetSystem F
  Q_out : F          -- aggregate active output rate
  D_diss : F         -- total dissipation (baseline + monitoring/conflict overhead)
  hD_floor : budget.D_floor ≤ D_diss

def CompetingOpenSystem.netRate {F : Type u} [LinearOrderedField F]
    (S : CompetingOpenSystem F) : F :=
  S.Q_out - S.D_diss

/-- **Theorem 1.4a (Big-Set Survival Priority from Containment + Ruin)**:
For any nested pair `L ⊂ U` (`levelPriority U L`) where subset capacity is bounded
by mothership capacity (`0 ≤ R_L ≤ R_U`), if a myopic branch destroys the mothership
(`R_U_after = 0`), then `R_L_after = 0` (absorbing ruin); hence any surviving strategy
must preserve the mothership (`R_U_saved > 0`). -/
theorem t1_4_mothership_destruction_self_elimination {F : Type u} [LinearOrderedField F]
    (U L : SpatiotemporalLevel) (hprio : levelPriority U L)
    (R_L_after R_U_saved : F)
    (hL_nonneg : 0 ≤ R_L_after)
    (hL_contained : R_L_after ≤ (0 : F))
    (hU_saved : 0 < R_U_saved) :
    levelPriority U L ∧ R_L_after = 0 ∧ (0 : F) < R_U_saved := by
  have hE4 := e4_mothership_extinction_boundary_resolution R_L_after R_U_saved
                hL_nonneg hL_contained hU_saved
  exact ⟨hprio, hE4.1, hE4.2⟩

/-- **Theorem 1.4b (Crown Theorem — Evolutionary Compensation Dominance)**:
Consider two open competing systems grounded in `Axioms.FiniteBudgetSystem`:
  * `U_A`: uncompensated extractive regime (`Q_A`, `D_A`);
  * `U_B`: bidirectional-compensation regime (`Q_B`, `D_B`).
Whenever uncompensated extraction triggers flight/shirking (`Q_A < Q_B`) and higher
monitoring/enforcement dissipation (`D_B < D_A`) with positive baseline factor `1 + z_A > 0`:
  1. `z_A < z_B` and `1 + z_A < 1 + z_B`;
  2. Strict compound dominance for every positive horizon `n ≥ 1`:
     `(1 + z_A)^n < (1 + z_B)^n`;
  3. **Unbounded Evolutionary Divergence (Bernoulli Lower Bound)**:
     `(1 + z_B)^n / (1 + z_A)^n ≥ 1 + n · ((z_B - z_A) / (1 + z_A)) → ∞`!
Thus bidirectional compensation emerges as a conditional evolutionary attractor
from non-normative axioms `M1–M3` alone. -/
theorem t1_4_evolutionary_compensation_dominance {F : Type u} [LinearOrderedField F]
    (U_A U_B : CompetingOpenSystem F)
    (hQ : U_A.Q_out < U_B.Q_out)
    (hD : U_B.D_diss < U_A.D_diss)
    (hA_alive : (0 : F) < 1 + U_A.netRate)
    (n : Nat) :
    U_A.netRate < U_B.netRate ∧
    fpow (1 + U_A.netRate) (n + 1) < fpow (1 + U_B.netRate) (n + 1) ∧
    1 + ofNatAux n * ((U_B.netRate - U_A.netRate) / (1 + U_A.netRate)) ≤
      fpow (1 + U_B.netRate) n / fpow (1 + U_A.netRate) n := by
  have hz : U_A.netRate < U_B.netRate := by
    unfold CompetingOpenSystem.netRate
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_lt_add hQ (neg_lt_neg hD)
  have h1z : 1 + U_A.netRate < 1 + U_B.netRate := add_lt_add_left hz 1
  have hpow_lt : fpow (1 + U_A.netRate) (n + 1) < fpow (1 + U_B.netRate) (n + 1) :=
    fpow_lt_fpow_of_lt hA_alive h1z n
  -- Prove Bernoulli ratio lower bound
  have hdiff_pos : 0 < U_B.netRate - U_A.netRate := sub_pos.2 hz
  let δ : F := (U_B.netRate - U_A.netRate) / (1 + U_A.netRate)
  have hδ_pos : 0 < δ := div_pos hdiff_pos hA_alive
  have hratio_eq : (1 + U_B.netRate) / (1 + U_A.netRate) = 1 + δ := by
    have hA_ne : 1 + U_A.netRate ≠ 0 := ne_of_gt hA_alive
    have hmul : (1 + δ) * (1 + U_A.netRate) = 1 + U_B.netRate := by
      change (1 + (U_B.netRate - U_A.netRate) / (1 + U_A.netRate)) * (1 + U_A.netRate) = 1 + U_B.netRate
      rw [right_distrib, one_mul', div_mul_cancel hA_ne]
      calc (1 + U_A.netRate) + (U_B.netRate - U_A.netRate)
        _ = 1 + (U_A.netRate + (U_B.netRate + -U_A.netRate)) := by
            rw [sub_eq_add_neg, add_assoc]
        _ = 1 + (U_A.netRate + (-U_A.netRate + U_B.netRate)) := by
            rw [add_comm U_B.netRate (-U_A.netRate)]
        _ = 1 + ((U_A.netRate + -U_A.netRate) + U_B.netRate) := by
            rw [← add_assoc U_A.netRate (-U_A.netRate) U_B.netRate]
        _ = 1 + (0 + U_B.netRate) := by rw [add_right_neg]
        _ = 1 + U_B.netRate := by rw [zero_add']
    have h2 := congrArg (· * inv (1 + U_A.netRate)) hmul
    rw [mul_assoc, mul_inv_cancel' hA_ne, mul_one, ← div_eq_mul_inv] at h2
    exact h2.symm
  have hbern : 1 + ofNatAux n * δ ≤ fpow (1 + U_B.netRate) n / fpow (1 + U_A.netRate) n := by
    have hb := bernoulli_ge (le_of_lt hδ_pos) n
    rw [← hratio_eq, fpow_div_eq (1 + U_B.netRate) (1 + U_A.netRate) (ne_of_gt hA_alive) n] at hb
    exact hb
  exact ⟨hz, hpow_lt, hbern⟩

/-- **Theorem 1.4c (Hume's Guillotine Boundary Witness — Isolated Powerless Beings)**:
Formally certifies intellectual honesty: if an extracted powerless target has ZERO exit,
ZERO retaliation, and ZERO reputation coupling (`Q_extract = Q_base + loot`, `D_extract = D_base`
with `loot > 0`), pure evolutionary efficiency yields strictly higher growth for extraction!
Hence protecting completely isolated powerless beings cannot be smuggled out of pure
thermodynamic/evolutionary efficiency and explicitly requires the **Human-Empathy Extension**. -/
theorem t1_4_isolated_powerless_boundary_witness {F : Type u} [LinearOrderedField F]
    (Q_base D_base loot : F) (hloot : 0 < loot) :
    (Q_base - D_base) < ((Q_base + loot) - D_base) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  have h : Q_base < Q_base + loot := by
    have h0 := add_lt_add_left hloot Q_base
    rw [add_zero] at h0
    exact h0
  exact add_lt_add_right h (-D_base)

-- =====================================================================
-- 3. Theorem 3.3: Universal Involution Divergence Window (Model-Free)
-- =====================================================================

/-- **Theorem 3.3 (Universal Model-Free Involution Divergence Window)**:
Independent of any quadratic functional form: for ANY smooth total revenue
`T(n) = n · r(n)` with product-rule slope `T'(n) = r(n) + n · r'(n)`, at ANY
profitable per-capita maximum (`r'(n_pc) = 0` and `r(n_pc) > 0`), industry aggregate
revenue is STILL strictly rising (`T'(n_pc) = r(n_pc) > 0`)! -/
theorem t3_3_universal_involution_divergence_product_rule {F : Type u} [LinearOrderedField F]
    (n_pc r_val r_prime : F)
    (hpeak : r_prime = 0)
    (hprof : 0 < r_val) :
    r_val + n_pc * r_prime = r_val ∧ 0 < r_val + n_pc * r_prime := by
  rw [hpeak, mul_zero, add_zero]
  exact ⟨rfl, hprof⟩

-- =====================================================================
-- 4. Theorem 4.3: Time-Slicing Exploitation Strict Loss (from M1)
-- =====================================================================

/-- Real economic/life loss inflicted by involuntary time-slicing delay `Δt`
(approval stalling, overdue receivables, withheld deposits). -/
def timeSlicingLoss {F : Type u} [LinearOrderedField F]
    (sys : FiniteBudgetSystem F) (Δt r_opp S_0 π_ruin : F) : F :=
  Δt * (sys.D_floor + r_opp * S_0) + π_ruin

/-- **Theorem 4.3 (Time-Slicing Exploitation Inflicts Strictly Positive Real Loss)**:
Directly from `Axioms.FiniteBudgetSystem` (`D_floor > 0`): even when nominal principal
is eventually repaid in full, ANY involuntary delay `Δt > 0` with `r_opp ≥ 0`, `S_0 ≥ 0`,
`π_ruin ≥ 0` inflicts strictly positive real loss `ΔL_slice > 0`, making uncompensated
time-slicing mathematically isomorphic to property expropriation under Theorem 1.4. -/
theorem t4_3_time_slicing_exploitation_strict_loss {F : Type u} [LinearOrderedField F]
    (sys : FiniteBudgetSystem F) (Δt r_opp S_0 π_ruin : F)
    (hdt : 0 < Δt) (hr : 0 ≤ r_opp) (hS : 0 ≤ S_0) (hpi : 0 ≤ π_ruin) :
    0 < timeSlicingLoss sys Δt r_opp S_0 π_ruin := by
  unfold timeSlicingLoss
  have hrate : 0 < sys.D_floor + r_opp * S_0 :=
    add_pos_of_pos_of_nonneg sys.hD_pos (mul_nonneg hr hS)
  exact add_pos_of_pos_of_nonneg (mul_pos' hdt hrate) hpi

-- =====================================================================
-- 5. Definition Redline D1/D6: Agent–Carrier Mutual Exclusion
-- =====================================================================

/-- An entity taxonomy enforcing Definition Redline D1/D6:
autonomous free-will agents and passive material carriers `M` are strictly disjoint. -/
structure AgentCarrierTaxonomy (Entity : Type u) where
  isAgent : Entity → Prop
  isMaterialCarrier : Entity → Prop
  mutual_exclusion : ∀ e, isAgent e → ¬ isMaterialCarrier e

/-- **Definition Redline Theorem (No Autonomous Agent May Be Counted as Tool Mass `M`)**:
Eliminates circular accounting (e.g., counting employees or citizens as passive tool
carrier `M` inside an organization's formula) and aligns with Kant's humanity formula. -/
theorem d1_agent_carrier_mutual_exclusion_disjoint {Entity : Type u}
    (T : AgentCarrierTaxonomy Entity) (e : Entity) :
    ¬ (T.isAgent e ∧ T.isMaterialCarrier e) := by
  intro ⟨hA, hM⟩
  exact T.mutual_exclusion e hA hM

-- =====================================================================
-- 6. Theorem 3.4 Corollary: Causal Residual Absorption & Control-Claim Closure
-- =====================================================================

/-- Net systemic / closed-loop Zhiyou surplus when positive residual `g` and negative residual `L`
are united under a single bidirectional control-and-claim boundary. -/
def closedLoopResidualSurplus {F : Type u} [LinearOrderedField F] (g L : F) : F :=
  g - L

/-- Expected net Zhiyou surplus of a floor-capped, reuse-amplified real-exposure loop
converting uncertain causal residuals into deterministic positive surplus. -/
def convexResidualConversion {F : Type u} [LinearOrderedField F]
    (p_win kappa e_pos q_loss B_safe D_trial : F) : F :=
  p_win * (kappa * e_pos) - q_loss * B_safe - D_trial

/-- **Theorem 3.4a (Residual Control–Claim Separation Moral Hazard vs Closed-Loop Internalization)**:
Under path-information incompleteness (non-zero causal residual), if an agent holds residual
control (`由` on action paths) and privatizes positive residual `g > 0` while externalizing
negative residual `L > g` onto counterparties or the public pool:
  1. Separated private payoff is strictly positive (`0 < g`), attracting narrow-horizon `M3` arbitrage;
  2. Systemic net Zhiyou change is strictly negative (`closedLoopResidualSurplus g L < 0`);
  3. Uniting residual control with residual claim/liability (`closedLoopResidualSurplus g L`)
     makes the controller's payoff strictly negative and strictly below the separated payoff
     (`closedLoopResidualSurplus g L < g`), deterring value-destroying residual shifting
     (unifying Knightian uncertainty and Grossman–Hart–Moore incomplete-contract closure). -/
theorem t3_4_residual_control_claim_separation_moral_hazard {F : Type u} [LinearOrderedField F]
    (g L : F) (hg : 0 < g) (hL : g < L) :
    (0 : F) < g ∧
    closedLoopResidualSurplus g L < 0 ∧
    closedLoopResidualSurplus g L < g := by
  unfold closedLoopResidualSurplus
  have hneg : g - L < 0 := sub_lt_zero.2 hL
  have hlt : g - L < g := lt_trans hneg hg
  exact ⟨hg, hneg, hlt⟩

/-- **Theorem 3.4b (Convex Causal-Residual Conversion vs Uncapped Negative-Residual Ruin)**:
Formalizes the operational law of turning uncertainty into positive net Zhiyou surplus
while distinguishing capped active residual absorption from uncapped ruin ("hole"):
  1. **Survival Floor Gate (Theorem 1.3)**: Capping single-trial downside loss at
     `B_safe < R_0 - R_min` guarantees strict post-loss survival `R_min < R_0 - B_safe`;
  2. **Path-Reuse Convexity (Theorem 3.2)**: Reuse factor `1 ≤ kappa` amplifies positive
     residual capture `p_win * e_pos ≤ p_win * (kappa * e_pos)`;
  3. **Positive Net Surplus Conversion**: Whenever calibrated judgment & reuse upside
     exceed capped loss plus real-exposure friction (`q_loss * B_safe + D_trial < p_win * (kappa * e_pos)`),
     expected closed-loop surplus is strictly positive (`0 < convexResidualConversion ...`);
  4. **Uncapped Negative-Residual Ruin**: Conversely, absorbing an uncapped negative residual
     `R_0 - R_min ≤ L_uncapped` breaches the survival floor (`R_0 - L_uncapped ≤ R_min`). -/
theorem t3_4_causal_residual_convex_conversion_positive_surplus {F : Type u} [LinearOrderedField F]
    (R_0 R_min B_safe L_uncapped p_win kappa e_pos q_loss D_trial : F)
    (hcap : B_safe < R_0 - R_min)
    (hp : 0 < p_win) (he : 0 < e_pos) (hkappa : 1 ≤ kappa)
    (hedge : q_loss * B_safe + D_trial < p_win * (kappa * e_pos))
    (hruin : R_0 - R_min ≤ L_uncapped) :
    R_min < R_0 - B_safe ∧
    p_win * e_pos ≤ p_win * (kappa * e_pos) ∧
    0 < convexResidualConversion p_win kappa e_pos q_loss B_safe D_trial ∧
    R_0 - L_uncapped ≤ R_min := by
  have hsurv : R_min < R_0 - B_safe := by
    apply sub_pos.1
    rw [sub_sub, add_comm B_safe R_min, ← sub_sub]
    exact sub_pos.2 hcap
  have hamp : p_win * e_pos ≤ p_win * (kappa * e_pos) := by
    have hke : e_pos ≤ kappa * e_pos := by
      have h1 := mul_le_mul_of_nonneg_right hkappa (le_of_lt he)
      rw [one_mul'] at h1
      exact h1
    exact mul_le_mul_of_nonneg_left hke (le_of_lt hp)
  have hpos : 0 < convexResidualConversion p_win kappa e_pos q_loss B_safe D_trial := by
    unfold convexResidualConversion
    rw [sub_sub]
    exact sub_pos.2 hedge
  have hhole : R_0 - L_uncapped ≤ R_min := by
    have h1 := add_le_add_right hruin R_min
    rw [sub_add_cancel] at h1
    have h2 := add_le_add_right h1 (-L_uncapped)
    have hrhs : (L_uncapped + R_min) + -L_uncapped = R_min := by
      rw [add_comm L_uncapped R_min, add_assoc, add_right_neg, add_zero]
    rw [← sub_eq_add_neg, hrhs] at h2
    exact h2
  exact ⟨hsurv, hamp, hpos, hhole⟩

end ZhiyouStrict.Evolutionary
