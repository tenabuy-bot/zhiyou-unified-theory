import ZhiyouStrict.OrderedField
import ZhiyouStrict.Axioms

/-!
# Tier 6: V9.5 Cross-Disciplinary Expansion Theorems (`ZhiyouStrict/T6_CrossDisciplinaryTheorems.lean`)

Zero-dependency, pure constructive Lean 4.36.0 formalization of the four flagship
`★★★★★` cross-disciplinary theorems newly evolved from the three non-normative
meta-axioms (`M1` Dissipation, `M2` Zhiyou Closure & Boundaries, `M3` Zhiyou-Maximization
within Perceived Horizon):

  1. **Theorem N1 — Virtual–Real Mispricing Arbitrage Law (Gresham / Goodhart / Cobra)**:
     - `t6_n1_mispricing_arbitrage_bad_drives_out_good`: Whenever a virtual metric assigns
       equal nominal payoff `V_nom` to high-real-quality (`c_H, v_H`) and low-real-quality
       (`c_L < c_H, v_L < v_H`) output while expected audit penalty `p · F_pen < c_H - c_L`,
       low-quality output strictly dominates under `M3` (`π_L > π_H`), yet causes strictly
       negative systemic net value change under `M2` (`v_L - c_L < v_H - c_H`).
     - `t6_n1_verification_compensation_restores_good`: Once real verification & penalty
       satisfies `p · F_pen > c_H - c_L`, high-quality output strictly dominates (`π_H > π_L`).

  2. **Theorem N4 — Property Granularity Interior Optimum Law (Commons vs Anticommons)**:
     - `t6_n4_property_granularity_unique_interior_optimum`: Modeling commons extraction loss
       `a / k` and anticommons veto-holdout friction `b · k` with `a = b · (k*)^2` (`b, k* > 0`),
       total institutional dissipation `D(k) = a / k + b · k` obeys the exact identity
       `D(k) - D(k*) = b · (k - k*)^2 / k`, proving a unique strict global minimum at `k = k*`
       (and unique strict global maximum of net systemic output `W_0 - D(k)`).
     - `t6_n4_commons_and_anticommons_unbounded_collapse`: Proves BOTH extremes (`k → 0+`
       under-defined commons and `k → ∞` over-fragmented anticommons) breach any finite
       dissipation ceiling `M > 0`.

  3. **Theorem N6 — Unpriced Non-Cooperative Shortcut Degradation Law (Braess's Paradox)**:
     - `t6_n6_braess_unpriced_shortcut_strict_degradation`: For EVERY positive network flow `N > 0`,
       adding a zero-latency unpriced shortcut `A → B` strictly attracts flow away from any
       interior split (`x1, x2 > 0`) to the all-shortcut Nash equilibrium, strictly worsening
       EVERY agent's travel time from `(3/2)N` to `2N` (per-agent waste `N/2 > 0`, global
       systemic rank-drop `N^2/2 > 0`).
     - `t6_n6_braess_pigouvian_toll_eliminates_degradation`: Pricing the shortcut with a
       Pigouvian congestion toll `τ > N / 2` strictly blocks the destructive shortcut deviation
       at the symmetric optimum `(N/2, N/2)`, restoring the socially optimal travel time `(3/2)N`.

  4. **Theorem N11 — Local Defection & Multi-Level Immune Redundancy Law (Peto's Paradox / Corruption)**:
     - `t6_n11_local_defection_mothership_bleed`: Any sub-unit defection yielding local gain
       `g > 0` while inflicting mothership damage `L > g` is strictly chosen under narrow-horizon
       `M3` (`g > 0`) yet strictly degrades the mothership (`g - L < 0`).
     - `t6_n11_immune_redundancy_exponential_suppression`: For any single-layer defection escape
       hazard `q ∈ (0, 1)` and `k` independent immune/oversight layers, escape risk `q^k` strictly
       decays (`q^(k+1) < q^k`) and satisfies the constructive Bernoulli upper bound
       `q^k ≤ 1 / (1 + k · ((1 - q) / q))`, proving that linear growth in independent defense
       layers neutralizes arbitrary scale expansion `M > 0` (`M · q^k ≤ 1` whenever
       `M ≤ 1 + k · ((1 - q) / q)`).

Zero `sorry`, zero custom axioms, 100% constructive (`does not depend on any axioms`).
-/

namespace ZhiyouStrict.T6

open LinearOrderedField
open ZhiyouStrict

-- =====================================================================
-- 1. Theorem N1: Virtual-Real Mispricing Arbitrage (Gresham / Goodhart)
-- =====================================================================

/-- Agent's net payoff for delivering high-real-quality output at cost `c_H`. -/
def payoffHigh {F : Type u} [LinearOrderedField F] (V_nom c_H : F) : F :=
  V_nom - c_H

/-- Agent's expected net payoff for delivering low-real-quality output at cost `c_L`
under audit probability `p` and mispricing penalty `F_pen`. -/
def payoffLow {F : Type u} [LinearOrderedField F] (V_nom c_L p F_pen : F) : F :=
  V_nom - c_L - p * F_pen

/-- **Theorem N1a (Virtual–Real Mispricing Arbitrage: Bad Drives Out Good)**:
When a virtual nominal scale assigns identical nominal payoff `V_nom` to high-quality
(`c_H, v_H`) and low-quality (`c_L < c_H, v_L < v_H`) output, and expected verification
penalty `p · F_pen` falls strictly below the cost-cutting gap `c_H - c_L`:
  1. Exact micro arbitrage gap: `payoffLow - payoffHigh = (c_H - c_L) - p · F_pen > 0`;
  2. Strict micro dominance under `M3`: `payoffHigh < payoffLow`;
  3. Whenever real net social surplus of high quality exceeds low quality
     (`v_L - c_L < v_H - c_H`), switching induces a strictly negative systemic rank-drop. -/
theorem t6_n1_mispricing_arbitrage_bad_drives_out_good {F : Type u} [LinearOrderedField F]
    (V_nom c_H c_L v_H v_L p F_pen : F)
    (hpen : p * F_pen < c_H - c_L)
    (hsoc : v_L - c_L < v_H - c_H) :
    payoffLow V_nom c_L p F_pen - payoffHigh V_nom c_H = (c_H - c_L) - p * F_pen ∧
    payoffHigh V_nom c_H < payoffLow V_nom c_L p F_pen ∧
    (v_L - c_L) - (v_H - c_H) < 0 := by
  have hgap : payoffLow V_nom c_L p F_pen - payoffHigh V_nom c_H = (c_H - c_L) - p * F_pen := by
    unfold payoffLow payoffHigh
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add, neg_neg]
    calc ((V_nom + -c_L) + -(p * F_pen)) + (-V_nom + c_H)
      _ = ((V_nom + -V_nom) + (c_H + -c_L)) + -(p * F_pen) := by
            rw [add_assoc (V_nom + -c_L), add_comm (-(p * F_pen)) (-V_nom + c_H),
                ← add_assoc (V_nom + -c_L), add_assoc V_nom (-c_L),
                add_comm (-c_L) (-V_nom + c_H), add_assoc (-V_nom) c_H (-c_L),
                ← add_assoc V_nom (-V_nom)]
      _ = (0 + (c_H + -c_L)) + -(p * F_pen) := by rw [add_right_neg]
      _ = (c_H + -c_L) + -(p * F_pen) := by rw [zero_add']
  have hpos : (0 : F) < (c_H - c_L) - p * F_pen := sub_pos.2 hpen
  have hdom : payoffHigh V_nom c_H < payoffLow V_nom c_L p F_pen := by
    apply sub_pos.1
    rw [hgap]
    exact hpos
  have hdrop : (v_L - c_L) - (v_H - c_H) < 0 := by
    have h1 : (0 : F) < (v_H - c_H) - (v_L - c_L) := sub_pos.2 hsoc
    have hneg : -((v_H - c_H) - (v_L - c_L)) < 0 := neg_lt_zero.2 h1
    have heq : -((v_H - c_H) - (v_L - c_L)) = (v_L - c_L) - (v_H - c_H) := by
      rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [heq] at hneg
    exact hneg
  exact ⟨hgap, hdom, hdrop⟩

/-- **Theorem N1b (Real Verification & Compensation Restores High Quality)**:
Once real-world verification & compensation satisfies `c_H - c_L < p · F_pen`,
delivering high-real-quality output strictly dominates low-quality arbitrage under `M3`. -/
theorem t6_n1_verification_compensation_restores_good {F : Type u} [LinearOrderedField F]
    (V_nom c_H c_L p F_pen : F)
    (hverify : c_H - c_L < p * F_pen) :
    payoffHigh V_nom c_H - payoffLow V_nom c_L p F_pen = p * F_pen - (c_H - c_L) ∧
    payoffLow V_nom c_L p F_pen < payoffHigh V_nom c_H := by
  have hdiff : payoffHigh V_nom c_H - payoffLow V_nom c_L p F_pen = p * F_pen - (c_H - c_L) := by
    unfold payoffHigh payoffLow
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add, neg_add, neg_neg, neg_neg]
    calc (V_nom + -c_H) + ((-V_nom + c_L) + p * F_pen)
      _ = ((V_nom + -c_H) + (-V_nom + c_L)) + p * F_pen := (add_assoc _ _ _).symm
      _ = ((V_nom + -V_nom) + (-c_H + c_L)) + p * F_pen := by
            rw [add_assoc V_nom (-c_H), add_comm (-c_H) (-V_nom + c_L),
                add_assoc (-V_nom) c_L (-c_H), ← add_assoc V_nom (-V_nom),
                add_comm c_L (-c_H)]
      _ = (0 + (-c_H + c_L)) + p * F_pen := by rw [add_right_neg]
      _ = (-c_H + c_L) + p * F_pen := by rw [zero_add']
      _ = p * F_pen + -(c_H + -c_L) := by
            rw [add_comm, neg_add, neg_neg]
  refine ⟨hdiff, ?_⟩
  apply sub_pos.1
  rw [hdiff]
  exact sub_pos.2 hverify

-- =====================================================================
-- 2. Theorem N4: Property Granularity Interior Optimum (Commons vs Anticommons)
-- =====================================================================

/-- Total institutional dissipation at property granularity `k > 0`:
`a / k` (commons uninternalized extraction) + `b · k` (anticommons veto friction). -/
def institutionalDissipation {F : Type u} [LinearOrderedField F] (a b k : F) : F :=
  a / k + b * k

/-- Net systemic output under property granularity `k > 0`. -/
def netInstitutionalOutput {F : Type u} [LinearOrderedField F] (W_0 a b k : F) : F :=
  W_0 - institutionalDissipation a b k

/-- **Theorem N4a (Unique Interior Property-Granularity Optimum)**:
For any anticommons friction coefficient `b > 0` and optimal granularity `k_star > 0`,
setting `a = b · k_star^2` (so commons and anticommons marginal losses balance at `k_star`):
  1. Exact squared-deviation identity:
     `D(k) - D(k_star) = b · (k - k_star)^2 / k`;
  2. Strict global minimum of dissipation (`D(k_star) < D(k)`) and strict global maximum
     of net systemic output (`W(k) < W(k_star)`) for EVERY `k > 0` with `k ≠ k_star`. -/
theorem t6_n4_property_granularity_unique_interior_optimum {F : Type u} [LinearOrderedField F]
    (W_0 b k_star k : F)
    (hb : 0 < b) (hks : 0 < k_star) (hk : 0 < k) (hne : k ≠ k_star) :
    let a : F := b * (k_star * k_star)
    institutionalDissipation a b k - institutionalDissipation a b k_star =
      b * ((k - k_star) * (k - k_star)) / k ∧
    institutionalDissipation a b k_star < institutionalDissipation a b k ∧
    netInstitutionalOutput W_0 a b k < netInstitutionalOutput W_0 a b k_star := by
  intro a
  have hkne : k ≠ 0 := ne_of_gt hk
  have hksne : k_star ≠ 0 := ne_of_gt hks
  have hDstar : institutionalDissipation a b k_star = (2 : F) * (b * k_star) := by
    unfold institutionalDissipation
    have ha_div : a / k_star = b * k_star := by
      show (b * (k_star * k_star)) / k_star = b * k_star
      rw [← mul_assoc, ← mul_div_assoc, div_self hksne, mul_one]
    rw [ha_div, two_eq, right_distrib, one_mul']
  have hident :
      institutionalDissipation a b k - institutionalDissipation a b k_star =
        b * ((k - k_star) * (k - k_star)) / k := by
    rw [hDstar]
    unfold institutionalDissipation
    have hbk : b * k = (b * (k * k)) / k := by
      rw [← mul_assoc, ← mul_div_assoc, div_self hkne, mul_one]
    have h2bks : (2 : F) * (b * k_star) = (b * ((2 : F) * (k * k_star))) / k := by
      calc (2 : F) * (b * k_star)
        _ = (b * ((2 : F) * k_star)) := by
              rw [← mul_assoc, mul_comm (2 : F) b, mul_assoc]
        _ = ((b * ((2 : F) * k_star)) * k) / k := by
              rw [← mul_div_assoc, div_self hkne, mul_one]
        _ = (b * ((2 : F) * (k * k_star))) / k := by
              rw [mul_assoc b ((2 : F) * k_star) k, mul_assoc (2 : F) k_star k, mul_comm k_star k]
    calc a / k + b * k - (2 : F) * (b * k_star)
      _ = a / k + (b * (k * k)) / k - (b * ((2 : F) * (k * k_star))) / k := by
            rw [← hbk, ← h2bks]
      _ = (a + b * (k * k) - b * ((2 : F) * (k * k_star))) / k := by
            rw [← add_div, ← sub_div]
      _ = (b * (k_star * k_star + k * k - (2 : F) * (k * k_star))) / k := by
            show (b * (k_star * k_star) + b * (k * k) - b * ((2 : F) * (k * k_star))) / k = _
            rw [← left_distrib, ← mul_sub]
      _ = b * ((k - k_star) * (k - k_star)) / k := by
            have hsq : k_star * k_star + k * k - (2 : F) * (k * k_star) =
                (k - k_star) * (k - k_star) := by
              rw [sub_mul, mul_sub, mul_sub, mul_comm k_star k, two_eq, right_distrib, one_mul',
                  add_comm (k_star * k_star) (k * k),
                  sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                  neg_add, neg_add, neg_neg, add_assoc, add_assoc,
                  add_comm (k_star * k_star) (-(k * k_star) + -(k * k_star)), add_assoc]
            rw [hsq]
  have hdiff_ne : k - k_star ≠ 0 := by
    intro h0
    exact hne (sub_eq_zero.1 h0)
  have hsq_pos : (0 : F) < (k - k_star) * (k - k_star) := by
    rcases lt_trichotomy 0 (k - k_star) with hpos | heq | hneg
    · exact mul_pos' hpos hpos
    · exact False.elim (hdiff_ne heq.symm)
    · have hnp : 0 < -(k - k_star) := neg_pos.2 hneg
      have hm := mul_pos' hnp hnp
      rw [neg_mul_neg] at hm
      exact hm
  have hDlt : institutionalDissipation a b k_star < institutionalDissipation a b k := by
    apply sub_pos.1
    rw [hident]
    exact div_pos (mul_pos' hb hsq_pos) hk
  have hWlt : netInstitutionalOutput W_0 a b k < netInstitutionalOutput W_0 a b k_star := by
    unfold netInstitutionalOutput
    apply sub_pos.1
    have hrew : (W_0 - institutionalDissipation a b k_star) -
        (W_0 - institutionalDissipation a b k) =
        institutionalDissipation a b k - institutionalDissipation a b k_star := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc (W_0 + -institutionalDissipation a b k_star) +
          (-W_0 + institutionalDissipation a b k)
        _ = (W_0 + -W_0) + (institutionalDissipation a b k +
            -institutionalDissipation a b k_star) := by
              rw [add_assoc W_0, add_comm (-institutionalDissipation a b k_star),
                  add_assoc (-W_0), ← add_assoc W_0 (-W_0)]
        _ = 0 + (institutionalDissipation a b k + -institutionalDissipation a b k_star) := by
              rw [add_right_neg]
        _ = institutionalDissipation a b k + -institutionalDissipation a b k_star := by
              rw [zero_add']
    rw [hrew]
    exact sub_pos.2 hDlt
  exact ⟨hident, hDlt, hWlt⟩

/-- **Theorem N4b (Both Commons & Anticommons Extremes Breach Any Finite Ceiling)**:
For any `a, b > 0` and any finite survival threshold `M > 0`:
  1. Commons extreme (`0 < k < a / M`): `institutionalDissipation a b k > M`;
  2. Anticommons extreme (`M / b < k`): `institutionalDissipation a b k > M`. -/
theorem t6_n4_commons_and_anticommons_unbounded_collapse {F : Type u} [LinearOrderedField F]
    (a b M k_com k_anti : F)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hcom0 : 0 < k_com) (hcom : k_com < a / M)
    (hanti : M / b < k_anti) :
    M < institutionalDissipation a b k_com ∧
    M < institutionalDissipation a b k_anti := by
  have hMne : M ≠ 0 := ne_of_gt hM
  have hbne : b ≠ 0 := ne_of_gt hb
  have h1 : M < institutionalDissipation a b k_com := by
    unfold institutionalDissipation
    have hmul := mul_lt_mul_of_pos_right hcom hM
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hMne, mul_one] at hmul
    have hdiv := div_lt_div_of_pos_right hmul hcom0
    rw [mul_comm k_com M, ← mul_div_assoc, div_self (ne_of_gt hcom0), mul_one] at hdiv
    have hbk : 0 < b * k_com := mul_pos' hb hcom0
    have hadd := add_lt_add_left hbk (a / k_com)
    rw [add_zero] at hadd
    exact lt_trans hdiv hadd
  have h2 : M < institutionalDissipation a b k_anti := by
    unfold institutionalDissipation
    have hanti0 : 0 < k_anti := lt_trans (div_pos hM hb) hanti
    have hmul := mul_lt_mul_of_pos_left hanti hb
    rw [mul_comm b (M / b), div_eq_mul_inv, mul_assoc, inv_mul_cancel hbne, mul_one] at hmul
    have hak : 0 < a / k_anti := div_pos ha hanti0
    have hadd := add_lt_add_right hak (b * k_anti)
    rw [zero_add'] at hadd
    exact lt_trans hmul hadd
  exact ⟨h1, h2⟩

-- =====================================================================
-- 3. Theorem N6: Unpriced Non-Cooperative Shortcut Degradation (Braess)
-- =====================================================================

/-- Travel time on top path `S → A → T`: congestion edge `S→A` (flow `x1 + x3`) + constant `N`. -/
def braessTopTime {F : Type u} [LinearOrderedField F] (N x1 x3 : F) : F :=
  (x1 + x3) + N

/-- Travel time on bottom path `S → B → T`: constant `N` + congestion edge `B→T` (flow `x2 + x3`). -/
def braessBotTime {F : Type u} [LinearOrderedField F] (N x2 x3 : F) : F :=
  N + (x2 + x3)

/-- Travel time on shortcut path `S → A → B → T` with toll `τ`:
uses BOTH congestion edges `(x1 + x3) + (x2 + x3) + τ`. -/
def braessShortcutTime {F : Type u} [LinearOrderedField F] (x1 x2 x3 tau : F) : F :=
  (x1 + x3) + (x2 + x3) + tau

/-- **Theorem N6a (Braess Unpriced Shortcut Strict Degradation)**:
For EVERY positive total flow `N > 0`:
  1. Before adding the shortcut, symmetric flow `(N/2, N/2, 0)` gives equal travel time
     `T_before = (3/2)·N` on both routes;
  2. With an unpriced zero-latency shortcut (`τ = 0`), at ANY non-degenerate split
     `(x1, x2, x3)` with `x1 > 0, x2 > 0, x1 + x2 + x3 = N`, the shortcut strictly beats
     BOTH original paths (`T_short < T_top` and `T_short < T_bot`), pulling all flow to `(0, 0, N)`;
  3. At the resulting all-shortcut Nash equilibrium `(0, 0, N)`, EVERY driver's time strictly
     worsens from `(3/2)·N` to `2·N`, inflicting exact per-agent waste `N/2 > 0` and global
     systemic time-loss increase `N^2 / 2 > 0`. -/
theorem t6_n6_braess_unpriced_shortcut_strict_degradation {F : Type u} [LinearOrderedField F]
    (N x1 x2 x3 : F) (hN : 0 < N)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hsum : x1 + x2 + x3 = N) :
    let t_before : F := braessTopTime N (N / 2) 0
    let t_after : F := braessShortcutTime 0 0 N 0
    t_before = (3 : F) * N / 2 ∧
    braessShortcutTime x1 x2 x3 0 < braessTopTime N x1 x3 ∧
    braessShortcutTime x1 x2 x3 0 < braessBotTime N x2 x3 ∧
    t_after = (2 : F) * N ∧
    t_after - t_before = N / 2 ∧
    t_before < t_after ∧
    N * t_after - N * t_before = (N * N) / 2 ∧
    0 < N * t_after - N * t_before := by
  intro t_before t_after
  have ht_before : t_before = (3 : F) * N / 2 := by
    show (N / 2 + 0) + N = (3 : F) * N / 2
    rw [add_zero]
    have hN2 : N = (2 : F) * N / 2 := by
      rw [mul_comm (2 : F) N, ← mul_div_assoc, div_self two_ne_zero, mul_one]
    calc N / 2 + N
      _ = (1 : F) * N / 2 + (2 : F) * N / 2 := by rw [one_mul', ← hN2]
      _ = ((1 : F) * N + (2 : F) * N) / 2 := (add_div _ _ _).symm
      _ = ((1 : F) + 2) * N / 2 := by rw [← right_distrib]
      _ = (3 : F) * N / 2 := by
            have h12 : (1 : F) + 2 = 3 := by rw [add_comm, three_eq]
            rw [h12]
  have hshort_top : braessShortcutTime x1 x2 x3 0 < braessTopTime N x1 x3 := by
    unfold braessShortcutTime braessTopTime
    rw [add_zero]
    have hlt : x2 + x3 < N := by
      rw [← hsum]
      have h := add_lt_add_right hx1 (x2 + x3)
      rw [zero_add', ← add_assoc] at h
      exact h
    exact add_lt_add_left hlt (x1 + x3)
  have hshort_bot : braessShortcutTime x1 x2 x3 0 < braessBotTime N x2 x3 := by
    unfold braessShortcutTime braessBotTime
    rw [add_zero]
    have hlt : x1 + x3 < N := by
      rw [← hsum]
      have h := add_lt_add_right hx2 (x1 + x3)
      rw [zero_add'] at h
      have hre : x2 + (x1 + x3) = x1 + x2 + x3 := by
        rw [← add_assoc, add_comm x2 x1]
      rw [hre] at h
      exact h
    exact add_lt_add_right hlt (x2 + x3)
  have ht_after : t_after = (2 : F) * N := by
    show ((0 + N) + (0 + N)) + 0 = (2 : F) * N
    rw [zero_add', add_zero, two_eq, right_distrib, one_mul']
  have hgap : t_after - t_before = N / 2 := by
    rw [ht_after, ht_before]
    have h2N : (2 : F) * N = (4 : F) * N / 2 := by
      have h4 : (4 : F) = 2 * 2 := by
        rw [two_eq, left_distrib, mul_one, four_eq, three_eq, two_eq, add_assoc]
      rw [h4, mul_assoc, mul_comm (2 : F) (2 * N), ← mul_div_assoc, div_self two_ne_zero, mul_one]
    calc (2 : F) * N - (3 : F) * N / 2
      _ = (4 : F) * N / 2 - (3 : F) * N / 2 := by rw [h2N]
      _ = ((4 : F) * N - (3 : F) * N) / 2 := (sub_div _ _ _).symm
      _ = ((4 : F) - 3) * N / 2 := by rw [← sub_mul]
      _ = N / 2 := by
            have h43 : (4 : F) - 3 = 1 := by rw [four_eq, add_comm, add_sub_cancel]
            rw [h43, one_mul']
  have hlt_time : t_before < t_after := by
    apply sub_pos.1
    rw [hgap]
    exact div_pos hN zero_lt_two
  have htot_gap : N * t_after - N * t_before = (N * N) / 2 := by
    rw [← mul_sub, hgap, mul_div_assoc]
  have htot_pos : 0 < N * t_after - N * t_before := by
    rw [htot_gap]
    exact div_pos (mul_pos' hN hN) zero_lt_two
  exact ⟨ht_before, hshort_top, hshort_bot, ht_after, hgap, hlt_time, htot_gap, htot_pos⟩

/-- **Theorem N6b (Pigouvian Congestion Toll Restores Optimum)**:
Pricing the shortcut with a Pigouvian toll `τ > N / 2` makes the shortcut strictly
WORSE than both original routes at the symmetric split `(N/2, N/2, 0)`, eliminating the
destructive Braess deviation and preserving the optimal travel time `(3/2)·N`. -/
theorem t6_n6_braess_pigouvian_toll_eliminates_degradation {F : Type u} [LinearOrderedField F]
    (N tau : F) (htau : N / 2 < tau) :
    braessTopTime N (N / 2) 0 < braessShortcutTime (N / 2) (N / 2) 0 tau ∧
    braessBotTime N (N / 2) 0 < braessShortcutTime (N / 2) (N / 2) 0 tau := by
  have hhalf : N / 2 + N / 2 = N := by
    calc N / 2 + N / 2
      _ = (N + N) / 2 := (add_div N N 2).symm
      _ = ((1 : F) * N + (1 : F) * N) / 2 := by rw [one_mul']
      _ = ((1 : F) + 1) * N / 2 := by rw [← right_distrib]
      _ = (2 : F) * N / 2 := by rw [← two_eq]
      _ = N := by rw [mul_comm (2 : F) N, ← mul_div_assoc, div_self two_ne_zero, mul_one]
  have hshort : braessShortcutTime (N / 2) (N / 2) 0 tau = N + tau := by
    unfold braessShortcutTime
    rw [add_zero, hhalf]
  have htop : braessTopTime N (N / 2) 0 = N + N / 2 := by
    unfold braessTopTime
    rw [add_zero, add_comm]
  have hbot : braessBotTime N (N / 2) 0 = N + N / 2 := by
    unfold braessBotTime
    rw [add_zero]
  rw [hshort, htop, hbot]
  have hlt := add_lt_add_left htau N
  exact ⟨hlt, hlt⟩

-- =====================================================================
-- 4. Theorem N11: Local Defection & Multi-Level Immune Redundancy (Peto)
-- =====================================================================

/-- **Theorem N11a (Local Sub-Unit Defection vs Mothership Bleed)**:
In a nested organism or organization (cancer cell / corrupt official), if a sub-unit
defection yields local gain `g > 0` while imposing mothership damage `L > g`, then:
  1. Narrow-horizon `M3` strictly favors defection (`0 < g`);
  2. Mothership-boundary net change is strictly negative (`g - L < 0`). -/
theorem t6_n11_local_defection_mothership_bleed {F : Type u} [LinearOrderedField F]
    (g L : F) (hg : 0 < g) (hL : g < L) :
    (0 : F) < g ∧ g - L < 0 := by
  refine ⟨hg, ?_⟩
  have hpos : (0 : F) < L - g := sub_pos.2 hL
  have hneg : -(L - g) < 0 := neg_lt_zero.2 hpos
  have heq : -(L - g) = g - L := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
  rw [heq] at hneg
  exact hneg

/-- **Theorem N11b (Multi-Level Immune Redundancy Neutralizes Arbitrary Scale Expansion — Peto's Paradox)**:
Let `q ∈ (0, 1)` be the single-layer escape probability of a defective sub-unit (mutated cell
or corrupt actor), and let the host deploy `k` independent immune / oversight defense layers
so single-unit escape hazard is `q^k = fpow q k`. Then:
  1. Strict geometric suppression per added layer: `q^(k+1) < q^k`;
  2. Explicit constructive Bernoulli upper bound:
     `q^k ≤ 1 / (1 + k · ((1 - q) / q))`;
  3. **Scale Neutralization (Peto's Paradox & Mega-Organization Governance)**:
     For ANY scale expansion factor `M > 0`, choosing `k` layers such that
     `M ≤ 1 + k · ((1 - q) / q)` guarantees `M · q^k ≤ 1`. -/
theorem t6_n11_immune_redundancy_exponential_suppression {F : Type u} [LinearOrderedField F]
    (q M : F) (hq0 : (0 : F) < q) (hq1 : q < 1) (hM0 : (0 : F) < M) (k : Nat)
    (hscale : M ≤ 1 + ofNatAux k * ((1 - q) / q)) :
    fpow q (k + 1) < fpow q k ∧
    fpow q k ≤ 1 / (1 + ofNatAux k * ((1 - q) / q)) ∧
    M * fpow q k ≤ 1 := by
  have h1q0 : (0 : F) < 1 - q := sub_pos.2 hq1
  have h1q1 : 1 - q < 1 := by
    apply sub_pos.1
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add']
    exact hq0
  have hqeq : 1 - (1 - q) = q := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add']
  have hstrict := fpow_strict_lt_unit hq0 hq1 k
  have hbound_raw := z3_unmaintained_latent_decay_upper_bound (F := F) 1 (1 - q) zero_lt_one h1q0 h1q1 k
  unfold latentDecay at hbound_raw
  rw [one_mul', hqeq] at hbound_raw
  have hden_pos : (0 : F) < 1 + ofNatAux k * ((1 - q) / q) := lt_of_lt_of_le hM0 hscale
  have hprod : M * fpow q k ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hbound_raw (le_of_lt hM0)
    have h2 : M * (1 / (1 + ofNatAux k * ((1 - q) / q))) ≤
        (1 + ofNatAux k * ((1 - q) / q)) * (1 / (1 + ofNatAux k * ((1 - q) / q))) := by
      have hinv_nonneg : (0 : F) ≤ 1 / (1 + ofNatAux k * ((1 - q) / q)) :=
        le_of_lt (div_pos zero_lt_one hden_pos)
      exact mul_le_mul_of_nonneg_right hscale hinv_nonneg
    have h3 : (1 + ofNatAux k * ((1 - q) / q)) * (1 / (1 + ofNatAux k * ((1 - q) / q))) = 1 := by
      rw [div_eq_mul_inv 1, one_mul', mul_inv_cancel' (ne_of_gt hden_pos)]
    rw [h3] at h2
    exact le_trans h1 h2
  exact ⟨hstrict, hbound_raw, hprod⟩

end ZhiyouStrict.T6
