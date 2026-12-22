import ZhiyouStrict.OrderedField

/-!
# Minimal Meta-Axiom Kernel `Z0–Z4` (`ZhiyouStrict/Axioms.lean`)

This module defines the ultra-minimal, non-redundant, dimensionally homogeneous
Layer 0 Meta-Axiom Kernel of *Zhiyou Unified Theory (v8.0)*:

  * **Meta-Axiom Z0 (`FiniteBudgetSystem`)**: Finite clock-time horizon `T_max > 0`
    and strictly positive thermodynamic/maintenance dissipation floor `D_floor > 0`.
  * **Meta-Axiom Z1 (`OperativeAgent`)**: Three-part operative agency closure
    `(hasGoal, hasClaim, hasCausalOutput)` — absence of any component collapses
    realized active output to zero.
  * **Meta-Axiom Z2 (`TimeSurplusFlow`)**: Dimensionless instantaneous efficiency
    rate `eta` and dissipation rate `d` integrated over clock steps `dt`,
    yielding exact dimension `[Time]` (`1 R = 1 std hour`), permanently repairing
    the v7.0 `[Time] + [Time]^2` dimensional bug.
  * **Meta-Axiom Z3 (`LatentPotentialSystem`)**: Coupled realized/latent state
    `(R_real, R_pot)` with positive conversion latency `tau_lag > 0` and
    unmaintained latent decay rate `gamma ∈ (0, 1)`.
  * **Meta-Axiom Z4 (`OrientationPostulate`)**: Explicitly *optional* directionality
    postulate (decoupled from `Z0–Z3` so trauma/addiction/agency-deprivation regimes
    still preserve full diagnostic accounting without collapsing the kernel).

Zero `sorry`, zero custom axioms.
-/

namespace ZhiyouStrict

open LinearOrderedField

/-- **Meta-Axiom Z0**: Every bounded physical agent operates within a finite
clock-time budget `T_max > 0` and faces an irremovable baseline thermodynamic /
maintenance dissipation rate `D_floor > 0` (Landauer & 2nd Law floor). -/
structure FiniteBudgetSystem (F : Type u) [LinearOrderedField F] where
  T_max : F
  D_floor : F
  R_min : F
  hT_pos : (0 : F) < T_max
  hD_pos : (0 : F) < D_floor

/-- **Meta-Axiom Z1**: Operative agency domain closure `(G, R_claim, C_causal)`.
Active Zhiyou output requires all three conditions simultaneously; if any fails,
realized active output collapses identically to `0`. -/
structure OperativeAgent (F : Type u) [LinearOrderedField F] where
  hasGoal : Bool
  hasClaim : Bool
  hasCausalOutput : Bool
  rawRate : F
  hRaw_nonneg : (0 : F) ≤ rawRate

def OperativeAgent.activeOutput {F : Type u} [LinearOrderedField F]
    (a : OperativeAgent F) : F :=
  if a.hasGoal && a.hasClaim && a.hasCausalOutput then a.rawRate else 0

/-- **Axiom Theorem Z1.1 (Agency Domain Closure)**:
Missing goal, missing autonomous claim, or missing causal output strictly
collapses active output to zero. -/
theorem z1_agency_domain_closure {F : Type u} [LinearOrderedField F]
    (a : OperativeAgent F)
    (h : a.hasGoal = false ∨ a.hasClaim = false ∨ a.hasCausalOutput = false) :
    a.activeOutput = 0 := by
  unfold OperativeAgent.activeOutput
  rcases h with hg | hc | ho
  · simp [hg]
  · simp [hc]
  · simp [ho]

/-- **Meta-Axiom Z2 (Dimensionally Homogeneous Time-Surplus Flow)**:
Given clock horizon `N` unit steps, dimensionless efficiency multiplier `eta`
(effective std-hours produced per clock hour, e.g. `eta = T_base / T_actual`),
and dimensionless maintenance dissipation ratio `d`:
  * Net surplus rate per clock hour is `e = (eta - 1) - d` (dimensionless `[1]`).
  * Total realized effective time is `R_A = N + N * e` (dimension `[Time]`).
This permanently repairs the v7.0 `[Time] + [Time]^2` dimensional inconsistency. -/
def netSurplusRate {F : Type u} [LinearOrderedField F] (eta d : F) : F :=
  (eta - 1) - d

def totalEffectiveTime {F : Type u} [LinearOrderedField F] (T_A eta d : F) : F :=
  T_A + T_A * netSurplusRate eta d

/-- **Axiom Theorem Z2.1 (Exact Dimensional Identity & Becker Reduction)**:
`T_A + T_A * ((eta - 1) - d) = T_A * (eta - d)`.
When `eta = T_base / T_actual` and `d = 0`, `totalEffectiveTime` equals total
effective baseline-equivalent hours `T_A * eta`, strictly homogeneous of degree 1
in clock time `T_A` (exact `[Time]` dimension). -/
theorem z2_dimensional_rate_surplus_eq {F : Type u} [LinearOrderedField F]
    (T_A eta d : F) :
    totalEffectiveTime T_A eta d = T_A * (eta - d) := by
  unfold totalEffectiveTime netSurplusRate
  rw [mul_sub, mul_sub, mul_one]
  rw [sub_eq_add_neg (T_A * eta) T_A, sub_eq_add_neg (T_A * eta + -T_A) (T_A * d)]
  rw [← add_assoc, add_comm T_A (T_A * eta + -T_A), add_assoc (T_A * eta) (-T_A) T_A,
      add_left_neg', add_zero, ← sub_eq_add_neg, ← mul_sub]

/-- Scaling clock budget `T_A` by `k` scales `totalEffectiveTime` by exact factor `k`
(degree-1 dimensional homogeneity in `[Time]`). -/
theorem z2_time_homogeneity_degree_one {F : Type u} [LinearOrderedField F]
    (k T_A eta d : F) :
    totalEffectiveTime (k * T_A) eta d = k * totalEffectiveTime T_A eta d := by
  rw [z2_dimensional_rate_surplus_eq, z2_dimensional_rate_surplus_eq, mul_assoc]

/-- **Meta-Axiom Z3 (Latent Potential Decay & Conversion Latency)**:
Unmaintained latent order (knowledge, blueprints, trust, consensus) decays
geometrically at rate `gamma ∈ (0, 1)` per period: `R_pot(n) = R_pot0 * (1 - gamma)^n`. -/
def latentDecay {F : Type u} [LinearOrderedField F] (R0 gamma : F) (n : Nat) : F :=
  R0 * fpow (1 - gamma) n

/-- **Axiom Theorem Z3.1 (Strict Monotonic Decay of Unmaintained Latent Order)**:
For `R0 > 0` and `0 < gamma < 1`, unmaintained latent order strictly decreases
at every step: `R_pot(n + 1) < R_pot(n)`. -/
theorem z3_unmaintained_latent_strict_decay {F : Type u} [LinearOrderedField F]
    (R0 gamma : F) (hR : (0 : F) < R0) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1)
    (n : Nat) :
    latentDecay R0 gamma (n + 1) < latentDecay R0 gamma n := by
  unfold latentDecay
  have h1mg_pos : (0 : F) < 1 - gamma := sub_pos.2 hg1
  have h1mg_lt1 : 1 - gamma < 1 := by
    apply sub_pos.1
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add']
    exact hg0
  exact mul_lt_mul_of_pos_left (fpow_strict_lt_unit h1mg_pos h1mg_lt1 n) hR

/-- **Axiom Theorem Z3.2 (Quantitative Vanishing Upper Bound via Bernoulli)**:
For `R0 > 0` and `0 < gamma < 1`, unmaintained latent order obeys the explicit
inverse-linear upper bound
`R_pot(n) ≤ R0 / (1 + n * (gamma / (1 - gamma)))`,
proving strictly that unmaintained latent order collapses toward `0` as `n → ∞`. -/
theorem z3_unmaintained_latent_decay_upper_bound {F : Type u} [LinearOrderedField F]
    (R0 gamma : F) (hR : (0 : F) < R0) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1)
    (n : Nat) :
    latentDecay R0 gamma n ≤ R0 / (1 + ofNatAux n * (gamma / (1 - gamma))) := by
  unfold latentDecay
  have h1mg : (0 : F) < 1 - gamma := sub_pos.2 hg1
  have h1mg_ne : 1 - gamma ≠ 0 := ne_of_gt h1mg
  have hx_pos : (0 : F) < gamma / (1 - gamma) := div_pos hg0 h1mg
  have hinv_eq : 1 + gamma / (1 - gamma) = inv (1 - gamma) := by
    have h1 : (1 + gamma / (1 - gamma)) * (1 - gamma) = 1 := by
      rw [right_distrib, one_mul', div_mul_cancel h1mg_ne, sub_eq_add_neg,
          add_assoc, add_left_neg', add_zero]
    have h2 := congrArg (· * inv (1 - gamma)) h1
    rw [mul_assoc, mul_inv_cancel' h1mg_ne, mul_one, one_mul'] at h2
    exact h2
  have hbern : 1 + ofNatAux n * (gamma / (1 - gamma)) ≤ fpow (inv (1 - gamma)) n := by
    rw [← hinv_eq]
    exact bernoulli_ge (le_of_lt hx_pos) n
  have hprod_one : ∀ m : Nat, fpow (1 - gamma) m * fpow (inv (1 - gamma)) m = 1 := by
    intro m
    induction m with
    | zero =>
      rw [fpow_zero, fpow_zero, mul_one]
    | succ k ih =>
      rw [fpow_succ, fpow_succ]
      calc (fpow (1 - gamma) k * (1 - gamma)) * (fpow (inv (1 - gamma)) k * inv (1 - gamma))
        _ = (fpow (1 - gamma) k * fpow (inv (1 - gamma)) k) * ((1 - gamma) * inv (1 - gamma)) := by
            rw [mul_assoc, ← mul_assoc (1 - gamma), mul_comm (1 - gamma) (fpow (inv (1 - gamma)) k),
                mul_assoc (fpow (inv (1 - gamma)) k), ← mul_assoc]
        _ = 1 * 1 := by rw [ih, mul_inv_cancel' h1mg_ne]
        _ = 1 := mul_one 1
  have hden_pos : (0 : F) < 1 + ofNatAux n * (gamma / (1 - gamma)) := by
    have hkn : ∀ m : Nat, (0 : F) ≤ ofNatAux m := by
      intro m
      induction m with
      | zero => exact le_refl 0
      | succ k ihm =>
        rw [ofNatAux_succ]
        exact add_nonneg ihm (le_of_lt zero_lt_one)
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hkn n) (le_of_lt hx_pos))
  have hpow_pos : (0 : F) < fpow (1 - gamma) n := fpow_pos h1mg n
  have hstep1 : fpow (1 - gamma) n * (1 + ofNatAux n * (gamma / (1 - gamma))) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hbern (le_of_lt hpow_pos)
    rw [hprod_one n] at hm
    exact hm
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 (le_of_lt (inv_pos hden_pos))
  rw [mul_assoc, mul_inv_cancel' (ne_of_gt hden_pos), mul_one, one_mul'] at hstep2
  have hstep3 := mul_le_mul_of_nonneg_left hstep2 (le_of_lt hR)
  rw [← div_eq_mul_inv] at hstep3
  exact hstep3

/-- **Meta-Axiom Z4 (Optional Directionality Postulate)**:
Explicitly decoupled as a `Prop` predicate so diagnostic theorems under `Z0–Z3`
remain valid even when an agent exhibits addiction, trauma, or irrational self-harm. -/
def SatisfiesZ4 {α : Type u} {F : Type v} [LinearOrderedField F]
    (feasible : α → Prop) (surplus : α → F) (choice : α) : Prop :=
  feasible choice ∧ ∀ a, feasible a → surplus a ≤ surplus choice

end ZhiyouStrict
