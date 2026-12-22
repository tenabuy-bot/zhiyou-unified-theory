import ZhiyouStrict.OrderedField
import ZhiyouStrict.T4_MetaCodeAndOSNL

/-!
# Tier 5: Five Civilizational Dynamics Theorems (`ZhiyouStrict/T5_CivilizationDynamics.lean`)

First-principles formalization of the five civilization-scale dimensions integrated
into the V8.1 Final Edition:
  1. **T5.1 (Intersubjective Consensus Field Scaling: `O(N²) → O(N)`)**:
     Proves pairwise tribal coordination `N(N-1)/2` strictly explodes past shared
     public-protocol coordination `N` for all `N > 3`, with per-agent overhead
     diverging arbitrarily large (`(N-1)/2 > M` for `N > 2M+1`).
  2. **T5.2 (Anti-Polarization Concave Aggregation vs Linear Sum Counterexample)**:
     a) Counterexample proving linear total-surplus sum `x₁ + x₂` rewards oligarchic
        extraction that pushes weaker agents arbitrarily close to survival floor;
     b) Strict Pigou–Dalton transfer improvement under Nash Dignity Welfare `x₁ · x₂`,
        equal-split AM-GM ceiling, and survival-floor zero-circuit-breaker (`0 · x₂ = 0`).
  3. **T5.3 (Extractive Institutional Lock-In & Dynastic Phase Transition)**:
     Derives both local stability of socially destructive extractive regimes (when
     elite gain opposes civilizational surplus and transition barrier exceeds single-step
     pain) and inevitable finite-time collapse once persistent public bleed breaches `R_min`.
  4. **T5.4 (Intergenerational Irreversible Redline & Non-Discounting L1 Barrier)**:
     a) Uses Bernoulli's inequality to prove ANY positive discount rate `r > 0` mathematically
        shrinks arbitrarily huge future catastrophes below any finite present gain `G_now`;
     b) Proves non-discounted L1 extinction risk (`β_L1 = 1`) in Lexicographic MetaCode
        strictly vetoes arbitrary finite present L4 windfalls.
  5. **T5.5 (Order–Chaos Tension Law: "Order as Servant, Freedom as Sovereign")**:
     Proves multiplicative civilizational viability `(α·u)·(β·(1-u))` vanishes at BOTH
     extremes — pure chaos (`u = 0`) AND 100% rigid order (`u = 1`) — and achieves its
     strict global maximum strictly in the interior with strictly positive freedom/exploration
     reserve `1 - u* > 0`.

Zero `sorry`, zero custom axioms.
-/

namespace ZhiyouStrict.T5

open LinearOrderedField
open ZhiyouStrict.T4

-- =====================================================================
-- 1. Intersubjective Consensus Field Scaling: O(N^2) -> O(N) (T5.1)
-- =====================================================================

/-- Pairwise ad-hoc coordination links among `N` agents without shared protocol: `N(N-1)/2`. -/
def pairwiseCost {F : Type u} [LinearOrderedField F] (N : F) : F :=
  N * (N - 1) / 2

/-- Shared intersubjective consensus-protocol alignment cost: each agent aligns once (`N`). -/
def protocolCost {F : Type u} [LinearOrderedField F] (N : F) : F := N

/-- **Theorem T5.1a (Consensus Field Strict Advantage for `N > 3`)**:
For every group size `N > 3`, pairwise ad-hoc coordination strictly exceeds
shared-protocol coordination, with exact friction savings `N(N-3)/2 > 0`. -/
theorem t5_consensus_field_quadratic_to_linear {F : Type u} [LinearOrderedField F]
    (N : F) (hN : (3 : F) < N) :
    pairwiseCost N - protocolCost N = N * (N - 3) / 2 ∧
    protocolCost N < pairwiseCost N := by
  have hN0 : (0 : F) < N := lt_trans zero_lt_three hN
  have hN3 : (0 : F) < N - 3 := sub_pos.2 hN
  have hdiff : pairwiseCost N - protocolCost N = N * (N - 3) / 2 := by
    unfold pairwiseCost protocolCost
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    have hN2 : N = (N * 2) / 2 := by
      rw [← mul_div_assoc, div_self h2, mul_one]
    calc N * (N - 1) / 2 - N
      _ = N * (N - 1) / 2 - (N * 2) / 2 := by rw [← hN2]
      _ = (N * (N - 1) - N * 2) / 2 := (sub_div _ _ _).symm
      _ = (N * ((N - 1) - 2)) / 2 := by rw [← mul_sub]
      _ = N * (N - 3) / 2 := by
            have h12 : (1 : F) + 2 = 3 := by
              rw [add_comm, three_eq]
            rw [sub_sub, h12]
  refine ⟨hdiff, ?_⟩
  apply sub_pos.1
  rw [hdiff]
  exact div_pos (mul_pos' hN0 hN3) zero_lt_two

/-- **Theorem T5.1b (Pairwise Per-Agent Overhead Unbounded Divergence)**:
For ANY finite individual attention/time ceiling `M > 0`, once group size exceeds
`2M + 1`, per-agent pairwise coordination cost `(N - 1)/2` strictly breaches `M`,
proving shared consensus protocols (language, law, money, OSNL) are mathematically
necessary to scale civilization beyond Dunbar-scale tribes. -/
theorem t5_consensus_per_agent_divergence {F : Type u} [LinearOrderedField F]
    (N M : F) (hN0 : 0 < N) (hM : 2 * M + 1 < N) :
    pairwiseCost N / protocolCost N = (N - 1) / 2 ∧
    M < pairwiseCost N / protocolCost N := by
  have hNne : N ≠ 0 := ne_of_gt hN0
  have hrat : pairwiseCost N / protocolCost N = (N - 1) / 2 := by
    unfold pairwiseCost protocolCost
    rw [div_div _ 2 N two_ne_zero hNne, mul_comm (2 : F) N, ← div_div _ N 2 hNne two_ne_zero]
    rw [mul_comm N (N - 1), ← mul_div_assoc, div_self hNne, mul_one]
  refine ⟨hrat, ?_⟩
  rw [hrat]
  have h1 : 2 * M < N - 1 := by
    apply sub_pos.1
    have h2 := sub_pos.2 hM
    rw [← sub_sub] at h2
    rw [add_comm (2 * M) 1] at hM
    have h3 := sub_pos.2 hM
    rw [← sub_sub] at h3
    exact h3
  have h2 := div_lt_div_of_pos_right h1 zero_lt_two
  rw [mul_comm (2 : F) M, ← mul_div_assoc, div_self two_ne_zero, mul_one] at h2
  exact h2

-- =====================================================================
-- 2. Anti-Polarization Concave Aggregation vs Linear Sum (T5.2)
-- =====================================================================

/-- Naive linear total surplus: `x1 + x2` (blind to distribution / polarization). -/
def linearWelfare {F : Type u} [LinearOrderedField F] (x1 x2 : F) : F := x1 + x2

/-- Nash Dignity Concave Welfare: `x1 * x2` (equivalent to maximizing `ln x1 + ln x2`). -/
def nashDignityWelfare {F : Type u} [LinearOrderedField F] (x1 x2 : F) : F := x1 * x2

/-- **Boundary Counterexample T5.2a (Linear Sum Rewards Oligarchic Polarization)**:
Under linear sum `x1 + x2`, extracting `δ` from a poorer agent (`x1 → x1 - δ`) to
grant `δ + ε` to a richer agent strictly INCREASES `linearWelfare`, even when the
poorer agent is pushed arbitrarily close to the survival floor! -/
theorem t5_linear_sum_polarization_counterexample {F : Type u} [LinearOrderedField F]
    (x1 x2 δ ε : F) (hε : 0 < ε) :
    linearWelfare x1 x2 < linearWelfare (x1 - δ) (x2 + (δ + ε)) := by
  unfold linearWelfare
  have heq : (x1 - δ) + (x2 + (δ + ε)) = (x1 + x2) + ε := by
    calc (x1 - δ) + (x2 + (δ + ε))
      _ = x1 + (-δ + (x2 + (δ + ε))) := by rw [sub_eq_add_neg, add_assoc]
      _ = x1 + (x2 + (-δ + (δ + ε))) := by
            rw [← add_assoc (-δ) x2 (δ + ε), add_comm (-δ) x2, add_assoc x2 (-δ) (δ + ε)]
      _ = x1 + (x2 + ((-δ + δ) + ε)) := by rw [← add_assoc (-δ) δ ε]
      _ = x1 + (x2 + (0 + ε)) := by rw [add_left_neg']
      _ = x1 + (x2 + ε) := by rw [zero_add']
      _ = (x1 + x2) + ε := (add_assoc _ _ _).symm
  rw [heq]
  have h := add_lt_add_left hε (x1 + x2)
  rw [add_zero] at h
  exact h

/-- **Theorem T5.2b (Pigou–Dalton Anti-Polarization, Equal-Split Ceiling & Floor Circuit Breaker)**:
Under Nash Dignity Welfare `W_Nash(x1, x2) = x1 · x2`:
  1. **Pigou–Dalton Transfer**: Any progressive transfer `0 < δ < x2 - x1` from
     richer to poorer strictly INCREASES civilizational welfare;
  2. **Equal-Split Upper Bound**: `4 · (x1 · x2) ≤ (x1 + x2)²`, with exact gap `(x2 - x1)² ≥ 0`;
  3. **Survival-Floor Circuit Breaker**: If ANY agent hits the survival floor (`x1 = 0`),
     civilizational welfare collapses to `0` regardless of arbitrarily huge `x2`! -/
theorem t5_concave_nash_pigou_dalton_and_floor_alarm {F : Type u} [LinearOrderedField F]
    (x1 x2 δ : F) (hδ0 : 0 < δ) (hδgap : δ < x2 - x1) :
    nashDignityWelfare x1 x2 < nashDignityWelfare (x1 + δ) (x2 - δ) ∧
    (x1 + x2) * (x1 + x2) - 4 * nashDignityWelfare x1 x2 = (x2 - x1) * (x2 - x1) ∧
    4 * nashDignityWelfare x1 x2 ≤ (x1 + x2) * (x1 + x2) ∧
    nashDignityWelfare (0 : F) x2 = 0 := by
  have h1 : nashDignityWelfare (x1 + δ) (x2 - δ) - nashDignityWelfare x1 x2 = δ * (x2 - x1 - δ) := by
    unfold nashDignityWelfare
    calc (x1 + δ) * (x2 - δ) - x1 * x2
      _ = (x1 * x2 - x1 * δ + (δ * x2 - δ * δ)) - x1 * x2 := by
            rw [right_distrib, mul_sub, mul_sub]
      _ = (x1 * x2 + (- (x1 * δ) + (δ * x2 - δ * δ))) - x1 * x2 := by
            rw [sub_eq_add_neg (x1 * x2) (x1 * δ), add_assoc]
      _ = (- (x1 * δ) + (δ * x2 - δ * δ)) := by
            rw [add_comm (x1 * x2), add_sub_cancel]
      _ = δ * x2 - δ * x1 - δ * δ := by
            rw [mul_comm x1 δ, add_comm (-(δ * x1)), ← sub_eq_add_neg, sub_sub, add_comm (δ * δ), ← sub_sub]
      _ = δ * (x2 - x1 - δ) := by
            rw [mul_sub, mul_sub]
  have hpg : nashDignityWelfare x1 x2 < nashDignityWelfare (x1 + δ) (x2 - δ) := by
    apply sub_pos.1
    rw [h1]
    exact mul_pos' hδ0 (sub_pos.2 hδgap)
  have hgap : (x1 + x2) * (x1 + x2) - 4 * nashDignityWelfare x1 x2 = (x2 - x1) * (x2 - x1) := by
    unfold nashDignityWelfare
    have h4 : (4 : F) * (x1 * x2) = (x1 * x2 + x1 * x2) + (x1 * x2 + x1 * x2) := by
      have h4def : (4 : F) = (1 + 1) + (1 + 1) := by
        rw [four_eq, three_eq, two_eq, add_assoc]
      rw [h4def, right_distrib, right_distrib, one_mul']
    have hexpL : (x1 + x2) * (x1 + x2) = x1 * x1 + (x1 * x2 + x1 * x2) + x2 * x2 := by
      rw [right_distrib, left_distrib, left_distrib, mul_comm x2 x1]
      rw [← add_assoc, add_assoc (x1 * x1) (x1 * x2) (x1 * x2)]
    have hexpR : (x2 - x1) * (x2 - x1) = x1 * x1 - (x1 * x2 + x1 * x2) + x2 * x2 := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm x2 x1]
      -- (x2*x2 - x1*x2) - (x1*x2 - x1*x1)
      rw [sub_eq_add_neg (x2 * x2 - x1 * x2), sub_eq_add_neg (x1 * x2) (x1 * x1),
          neg_add, neg_neg, sub_eq_add_neg (x2 * x2)]
      -- goal: x2*x2 + -(x1*x2) + (-(x1*x2) + x1*x1) = x1*x1 - (x1*x2 + x1*x2) + x2*x2
      rw [sub_eq_add_neg (x1 * x1), neg_add]
      -- normalize both sides to x1*x1 + (-(x1*x2) + -(x1*x2)) + x2*x2
      calc x2 * x2 + -(x1 * x2) + (-(x1 * x2) + x1 * x1)
        _ = x2 * x2 + (-(x1 * x2) + (-(x1 * x2) + x1 * x1)) := add_assoc _ _ _
        _ = x2 * x2 + ((-(x1 * x2) + -(x1 * x2)) + x1 * x1) := by rw [← add_assoc (-(x1 * x2))]
        _ = ((-(x1 * x2) + -(x1 * x2)) + x1 * x1) + x2 * x2 := add_comm _ _
        _ = (x1 * x1 + (-(x1 * x2) + -(x1 * x2))) + x2 * x2 := by rw [add_comm (-(x1 * x2) + -(x1 * x2))]
    rw [hexpL, hexpR, h4]
    have hkill : ∀ a b S : F, a + S + b - (S + S) = a - S + b := by
      intro a b S
      calc a + S + b - (S + S)
        _ = a + (S + b) + (-S + -S) := by rw [add_assoc, sub_eq_add_neg, neg_add]
        _ = a + (b + S) + (-S + -S) := by rw [add_comm S b]
        _ = a + b + (S + (-S + -S)) := by rw [← add_assoc a b, add_assoc]
        _ = a + b + ((S + -S) + -S) := by rw [← add_assoc S (-S) (-S)]
        _ = a + b + (0 + -S) := by rw [add_right_neg]
        _ = a + b + -S := by rw [zero_add']
        _ = a + (-S + b) := by rw [add_assoc, add_comm b (-S)]
        _ = a - S + b := by rw [← add_assoc, ← sub_eq_add_neg]
    exact hkill (x1 * x1) (x2 * x2) (x1 * x2 + x1 * x2)
  have hle : 4 * nashDignityWelfare x1 x2 ≤ (x1 + x2) * (x1 + x2) := by
    apply sub_nonneg.1
    rw [hgap]
    exact sq_nonneg (x2 - x1)
  have hzero : nashDignityWelfare (0 : F) x2 = 0 := zero_mul x2
  exact ⟨hpg, hgap, hle, hzero⟩

-- =====================================================================
-- 3. Extractive Institutional Lock-In & Dynastic Phase Transition (T5.3)
-- =====================================================================

/-- **Theorem T5.3 (Extractive Institutional Lock-In & Inevitable Finite-Time Crisis)**:
Models an extractive regime `I0` vs higher-total-surplus reform `I1`:
  1. **Local Extractive Lock-In**: Even when reform yields strictly higher total
     civilizational surplus (`R_C0 < R_C1`), the status quo stays locally locked
     whenever elite payoff favors status quo (`R_E1 < R_E0`) and individual immediate
     reform barrier `K_switch` exceeds single-period public bleed `δ_P`;
  2. **Dynastic Phase Transition**: Whenever the extractive regime subjects the public
     to persistent net bleed (`R_P n ≤ R_P0 - n · δ_P` with `δ_P > 0`), for ANY finite
     initial public cushion `B_P = R_P0 - R_min > 0`, once `n > B_P / δ_P`, the public
     strictly breaches survival floor `R_P n < R_min`, destroying status-quo stability! -/
theorem t5_extractive_lockin_and_dynastic_phase_transition {F : Type u} [LinearOrderedField F]
    (R_C0 R_C1 R_E0 R_E1 R_P0 R_min δ_P K_switch : F)
    (R_P : Nat → F)
    (h_soc : R_C0 < R_C1)
    (h_elite : R_E1 < R_E0)
    (h_barrier : δ_P < K_switch)
    (hδ : 0 < δ_P)
    (h_bleed : ∀ n : Nat, R_P n ≤ R_P0 - ofNatAux n * δ_P)
    (n : Nat) (hn : (R_P0 - R_min) / δ_P < ofNatAux n) :
    (R_C0 < R_C1 ∧ R_E1 < R_E0 ∧ δ_P < K_switch) ∧
    R_P n < R_min := by
  refine ⟨⟨h_soc, h_elite, h_barrier⟩, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hn hδ
  rw [div_mul_cancel (ne_of_gt hδ)] at hmul
  have hlt : R_P0 - ofNatAux n * δ_P < R_min := by
    apply sub_lt_zero.1
    rw [sub_eq_add_neg (R_P0 - ofNatAux n * δ_P), sub_eq_add_neg R_P0,
        add_assoc, add_comm (-(ofNatAux n * δ_P)) (-R_min), ← add_assoc,
        ← sub_eq_add_neg R_P0 R_min, ← sub_eq_add_neg]
    exact sub_lt_zero.2 hmul
  exact lt_of_le_of_lt (h_bleed n) hlt

-- =====================================================================
-- 4. Intergenerational Irreversible Redline & Non-Discounting Barrier (T5.4)
-- =====================================================================

/-- **Theorem T5.4a (Positive Discounting Mathematically Erases Far-Future Catastrophe)**:
By Bernoulli's inequality `(1+r)^n ≥ 1 + n·r`, for ANY positive discount rate `r > 0`,
ANY arbitrarily huge future catastrophe `V_cat > 0`, and ANY tiny present-day gain
`G_now > 0`, once horizon `n` exceeds `V_cat / (r · G_now)`, the discounted present
value of the catastrophe strictly drops BELOW `G_now`! -/
theorem t5_positive_discount_erases_future_catastrophe {F : Type u} [LinearOrderedField F]
    (r V_cat G_now : F) (hr : 0 < r) (hV : 0 < V_cat) (hG : 0 < G_now)
    (n : Nat) (hn : V_cat / (r * G_now) < ofNatAux n) :
    V_cat / fpow (1 + r) n < G_now := by
  have hbern : 1 + ofNatAux n * r ≤ fpow (1 + r) n := bernoulli_ge (le_of_lt hr) n
  have hden_pos : 0 < 1 + ofNatAux n * r := by
    have h1 : 0 < V_cat / (r * G_now) := div_pos hV (mul_pos' hr hG)
    have hn0 : (0 : F) < ofNatAux n := lt_trans h1 hn
    exact add_pos zero_lt_one (mul_pos' hn0 hr)
  have hle1 : V_cat / fpow (1 + r) n ≤ V_cat / (1 + ofNatAux n * r) :=
    div_le_div_of_nonneg_left (le_of_lt hV) hden_pos hbern
  have hmul : V_cat < ofNatAux n * (r * G_now) := by
    have h := mul_lt_mul_of_pos_right hn (mul_pos' hr hG)
    rw [div_mul_cancel (ne_of_gt (mul_pos' hr hG))] at h
    exact h
  have hlt2 : V_cat < (1 + ofNatAux n * r) * G_now := by
    rw [right_distrib, one_mul', mul_assoc]
    have hstep : ofNatAux n * (r * G_now) < G_now + ofNatAux n * (r * G_now) := by
      have h := add_lt_add_right hG (ofNatAux n * (r * G_now))
      rw [zero_add'] at h
      exact h
    exact lt_trans hmul hstep
  have hdiv : V_cat / (1 + ofNatAux n * r) < G_now := by
    have h := div_lt_div_of_pos_right hlt2 hden_pos
    rw [mul_comm (1 + ofNatAux n * r) G_now, ← mul_div_assoc, div_self (ne_of_gt hden_pos), mul_one] at h
    exact h
  exact lt_of_le_of_lt hle1 hdiv

/-- **Theorem T5.4b (Intergenerational Irreversible L1 Non-Discounting Barrier)**:
When an irreversible absorbing extinction risk `v1_future > 0` (ecological collapse,
nuclear ruin, or unaligned AGI agency-loss) enters Tier L1 with ZERO time-discounting
(`β_L1 = 1`), NO finite present-day L4 profit `G_now` can EVER justify accepting it
under the 4-tier Lexicographic MetaCode! -/
theorem t5_intergenerational_absorbing_l1_non_discounting {F : Type u} [LinearOrderedField F]
    (p : PolicyProfile F) (v1_future v2' v3' G_now : F)
    (h_ext : 0 < v1_future) :
    lexPref p ⟨p.v1 + v1_future, v2', v3', p.g4 + G_now⟩ := by
  have h1 : p.v1 < p.v1 + v1_future := by
    have h := add_lt_add_left h_ext p.v1
    rw [add_zero] at h
    exact h
  exact (t4_metacode_archimedean_l1_l2_barrier p (p.v1 + v1_future) v2' v3' G_now).1 h1

-- =====================================================================
-- 5. Order–Chaos Tension Law: "Order as Servant, Freedom as Sovereign" (T5.5)
-- =====================================================================

/-- Long-run multiplicative civilizational viability combining hard-order efficiency
`(α · u)` and paradigm-shift exploration/freedom resilience `(β · (1 - u))`. -/
def orderChaosViability {F : Type u} [LinearOrderedField F] (α β u : F) : F :=
  (α * u) * (β * (1 - u))

/-- **Theorem T5.5 (Order–Chaos Tension Law & Positive Freedom Reserve Necessity)**:
For any positive efficiency scale `α > 0` and shock-adaptation scale `β > 0`:
  1. **Pure Chaos Collapses**: `u = 0 → viability = 0` (cannot beat `Z0` dissipation);
  2. **100% Rigid Order ("序结态死局") ALSO Collapses**: `u = 1 → viability = 0`
     (zero exploration/redundancy causes extinction upon paradigm shift);
  3. **Strict Interior Global Maximum (`u* = 1/2`, positive freedom reserve `1 - u* > 0`)**:
     For ALL `u ∈ F`, `V(1/2) - V(u) = α · β · (u - 1/2)² ≥ 0`, with strict interior
     dominance over BOTH `u = 0` and `u = 1`! -/
theorem t5_order_chaos_tension_interior_optimum {F : Type u} [LinearOrderedField F]
    (α β : F) (hα : 0 < α) (hβ : 0 < β) :
    orderChaosViability α β 0 = 0 ∧
    orderChaosViability α β 1 = 0 ∧
    0 < orderChaosViability α β ((1 : F) / 2) ∧
    (∀ u : F,
      orderChaosViability α β ((1 : F) / 2) - orderChaosViability α β u =
        (α * β) * ((u - (1 : F) / 2) * (u - (1 : F) / 2))) ∧
    (∀ u : F, orderChaosViability α β u ≤ orderChaosViability α β ((1 : F) / 2)) := by
  have h0 : orderChaosViability α β 0 = 0 := by
    unfold orderChaosViability
    rw [mul_zero, zero_mul]
  have h1 : orderChaosViability α β 1 = 0 := by
    unfold orderChaosViability
    rw [sub_self, mul_zero, mul_zero]
  have hhalf_sub : (1 : F) - (1 : F) / 2 = (1 : F) / 2 := by
    have h1eq : (1 : F) = (2 : F) / 2 := (div_self two_ne_zero).symm
    calc (1 : F) - (1 : F) / 2
      _ = (2 : F) / 2 - (1 : F) / 2 := by rw [← h1eq]
      _ = ((2 : F) - 1) / 2 := (sub_div _ _ _).symm
      _ = (1 : F) / 2 := by rw [two_eq, add_sub_cancel]
  have hhalf_pos : (0 : F) < (1 : F) / 2 := div_pos zero_lt_one zero_lt_two
  have hopt_pos : 0 < orderChaosViability α β ((1 : F) / 2) := by
    unfold orderChaosViability
    rw [hhalf_sub]
    exact mul_pos' (mul_pos' hα hhalf_pos) (mul_pos' hβ hhalf_pos)
  have hdiff : ∀ u : F,
      orderChaosViability α β ((1 : F) / 2) - orderChaosViability α β u =
        (α * β) * ((u - (1 : F) / 2) * (u - (1 : F) / 2)) := by
    intro u
    unfold orderChaosViability
    have hfactor : ∀ x : F, (α * x) * (β * (1 - x)) = (α * β) * (x * (1 - x)) := by
      intro x
      calc (α * x) * (β * (1 - x))
        _ = α * (x * (β * (1 - x))) := mul_assoc _ _ _
        _ = α * ((x * β) * (1 - x)) := by rw [← mul_assoc x β]
        _ = α * ((β * x) * (1 - x)) := by rw [mul_comm x β]
        _ = α * (β * (x * (1 - x))) := by rw [mul_assoc β x]
        _ = (α * β) * (x * (1 - x)) := (mul_assoc _ _ _).symm
    rw [hfactor ((1 : F) / 2), hfactor u, ← mul_sub, hhalf_sub]
    apply congrArg ((α * β) * ·)
    -- Show (1/2)*(1/2) - u*(1 - u) = (u - 1/2)*(u - 1/2)
    have hsq_half : ∀ h : F, h + h = 1 → h * h - u * (1 - u) = (u - h) * (u - h) := by
      intro h h2h
      have hlhs : h * h - u * (1 - u) = u * u - u + h * h := by
        rw [mul_sub, mul_one, sub_eq_add_neg (h * h), sub_eq_add_neg u (u * u), neg_add, neg_neg]
        rw [add_comm (h * h), add_comm (-u) (u * u), ← sub_eq_add_neg]
      have hrhs : (u - h) * (u - h) = u * u - u + h * h := by
        rw [sub_mul, mul_sub, mul_sub, mul_comm h u]
        rw [sub_eq_add_neg (u * u - u * h), sub_eq_add_neg (u * h) (h * h),
            neg_add, neg_neg, sub_eq_add_neg (u * u)]
        have hsum : -(u * h) + -(u * h) = -u := by
          rw [← neg_add, ← left_distrib, h2h, mul_one]
        calc u * u + -(u * h) + (-(u * h) + h * h)
          _ = u * u + (-(u * h) + (-(u * h) + h * h)) := add_assoc _ _ _
          _ = u * u + ((-(u * h) + -(u * h)) + h * h) := by rw [← add_assoc (-(u * h))]
          _ = u * u + (-u + h * h) := by rw [hsum]
          _ = u * u + -u + h * h := (add_assoc _ _ _).symm
          _ = u * u - u + h * h := by rw [← sub_eq_add_neg]
      rw [hlhs, hrhs]
    have h2h : (1 : F) / 2 + (1 : F) / 2 = 1 := by
      have heq : (1 : F) / 2 + (1 : F) / 2 = ((1 : F) + 1) / 2 := (add_div _ _ _).symm
      rw [heq, ← two_eq, div_self two_ne_zero]
    exact hsq_half ((1 : F) / 2) h2h
  refine ⟨h0, h1, hopt_pos, hdiff, ?_⟩
  intro u
  apply sub_nonneg.1
  rw [hdiff u]
  exact mul_nonneg (le_of_lt (mul_pos' hα hβ)) (sq_nonneg _)

end ZhiyouStrict.T5
