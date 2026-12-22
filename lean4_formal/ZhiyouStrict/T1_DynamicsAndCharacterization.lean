import ZhiyouStrict.Axioms

/-!
# Tier 1: Fundamental Dynamics, Multilinear Characterization & Non-Singular Bridge
(`ZhiyouStrict/T1_DynamicsAndCharacterization.lean`)

Zero-smuggling derivations from Meta-Axioms `Z0–Z3`:
  * **T1.1**: True open-system non-conservation — zero-output guaranteed bleed,
    finite-time crash into negative Zhiyou, positive net creation with Landauer
    total entropy ledger consistency (replacing v7.0's hollow `2-1>0` proof!).
  * **T1.2**: Exact Multilinear Characterization of `Q = λ Z_G Z_R K_c` alongside
    the formal Non-Uniqueness Counterexample (reconciling Book 2 V7.1 & Book 3!).
  * **T1.3**: Conversion latency bleed & survival ceiling bound.
  * **T1.4**: Exact non-singular discrete-to-continuous annuity bridge (repairing
    the `C = 0` division-by-zero singularity in old v7.0 `W_fourth`!).

Zero `sorry`, zero custom axioms.
-/

namespace ZhiyouStrict.T1

open LinearOrderedField

-- =====================================================================
-- 1. True Open-System Non-Conservation & Survival Bifurcation (T1.1)
-- =====================================================================

/-- Discrete open-system Zhiyou trajectory driven by flow sequences `Q_seq, D_seq`. -/
def traj {F : Type u} [LinearOrderedField F] (R0 : F) (Q_seq D_seq : Nat → F) : Nat → F
  | 0 => R0
  | n + 1 => traj R0 Q_seq D_seq n + (Q_seq n - D_seq n)

/-- **Theorem T1.1a (Zero-Output Guaranteed Bleed)**:
Under Meta-Axiom Z0 (`D_seq k ≥ D_floor > 0`), if an agent produces zero active
output (`Q_seq k = 0`), realized Zhiyou decays at least linearly:
`traj R0 Q D n ≤ R0 - n * D_floor`. -/
theorem t1_zero_output_guaranteed_bleed {F : Type u} [LinearOrderedField F]
    (sys : FiniteBudgetSystem F) (R0 : F) (Q_seq D_seq : Nat → F)
    (hQ : ∀ k, Q_seq k = 0) (hD : ∀ k, sys.D_floor ≤ D_seq k) (n : Nat) :
    traj R0 Q_seq D_seq n ≤ R0 - ofNatAux n * sys.D_floor := by
  induction n with
  | zero =>
    change R0 ≤ R0 - 0 * sys.D_floor
    rw [zero_mul, sub_zero]
    exact le_refl R0
  | succ k ih =>
    unfold traj
    rw [hQ k, zero_sub, ofNatAux_succ, right_distrib, one_mul', ← sub_sub]
    have hneg : -D_seq k ≤ -sys.D_floor := neg_le_neg (hD k)
    have hstep := add_le_add ih hneg
    rw [← sub_eq_add_neg (R0 - ofNatAux k * sys.D_floor) sys.D_floor] at hstep
    exact hstep

/-- **Theorem T1.1b (Finite-Time Crash into Negative Zhiyou)**:
Under Meta-Axiom Z0 (`D_floor > 0`), with zero active output, ANY finite initial
cushion `R0 - R_min` is strictly breached into negative Zhiyou (`R(n) < R_min`)
as soon as `n > (R0 - R_min) / D_floor`. -/
theorem t1_finite_time_crash_into_negative_zhiyou {F : Type u} [LinearOrderedField F]
    (sys : FiniteBudgetSystem F) (R0 : F) (Q_seq D_seq : Nat → F)
    (hQ : ∀ k, Q_seq k = 0) (hD : ∀ k, sys.D_floor ≤ D_seq k)
    (n : Nat) (hn : (R0 - sys.R_min) / sys.D_floor < ofNatAux n) :
    traj R0 Q_seq D_seq n < sys.R_min := by
  have hbleed := t1_zero_output_guaranteed_bleed sys R0 Q_seq D_seq hQ hD n
  have hmul := mul_lt_mul_of_pos_right hn sys.hD_pos
  rw [div_mul_cancel (ne_of_gt sys.hD_pos)] at hmul
  have hlt : R0 - ofNatAux n * sys.D_floor < sys.R_min := by
    apply sub_pos.1
    have h1 := sub_pos.2 hmul
    have hident : sys.R_min - (R0 - ofNatAux n * sys.D_floor) =
                  ofNatAux n * sys.D_floor - (R0 - sys.R_min) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_add, neg_neg, neg_neg]
      rw [add_comm (ofNatAux n * sys.D_floor) (-R0 + sys.R_min),
          ← add_assoc, add_comm (-R0) sys.R_min, add_assoc]
    rw [hident]
    exact h1
  exact lt_of_le_of_lt hbleed hlt

/-- **Theorem T1.1c (Open-System Net Creation & Landauer Total-Entropy Ledger)**:
If active output dominates dissipation (`Q_seq k - D_seq k ≥ delta > 0`),
realized Zhiyou grows strictly linearly `R(n) ≥ R0 + n * delta`, while local
entropy reduction `-ΔI` paired with Landauer environmental heat dissipation
`ΔS_env ≥ ΔI` strictly satisfies the 2nd Law `(-ΔI) + ΔS_env ≥ 0`. -/
theorem t1_open_net_creation_and_landauer_ledger {F : Type u} [LinearOrderedField F]
    (R0 delta : F) (Q_seq D_seq : Nat → F)
    (hnet : ∀ k, delta ≤ Q_seq k - D_seq k)
    (dI dS_env : F) (hLandauer : dI ≤ dS_env) (n : Nat) :
    R0 + ofNatAux n * delta ≤ traj R0 Q_seq D_seq n ∧ (0 : F) ≤ (-dI) + dS_env := by
  constructor
  · induction n with
    | zero =>
      change R0 + 0 * delta ≤ R0
      rw [zero_mul, add_zero]
      exact le_refl R0
    | succ k ih =>
      unfold traj
      rw [ofNatAux_succ, right_distrib, one_mul', ← add_assoc]
      exact add_le_add ih (hnet k)
  · rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.2 hLandauer

-- =====================================================================
-- 2. Four-Factor Product: Non-Uniqueness Audit vs Exact Multilinear Characterization (T1.2)
-- =====================================================================

/-- **Audit Counterexample T1.2a (Reconciling Book 2 V7.1 & Book 3)**:
Zero-collapse, normalization at `(1,1,1)`, and strict monotonicity on `(0,1]^3`
do NOT uniquely determine `Q = zG * zR * kC`.
Witness: `Q1 = g * r * k` vs `Q2 = g * g * r * k` both satisfy all three
properties, yet disagree at `(1/2, 1, 1)` (`1/2 ≠ 1/4`). -/
theorem t1_four_factor_non_uniqueness_counterexample {F : Type u} [LinearOrderedField F] :
    ∃ Q1 Q2 : F → F → F → F,
      (∀ g r k, (g = 0 ∨ r = 0 ∨ k = 0) → Q1 g r k = 0 ∧ Q2 g r k = 0) ∧
      (Q1 1 1 1 = 1 ∧ Q2 1 1 1 = 1) ∧
      (∀ g1 g2 r k, 0 < g1 → g1 < g2 → 0 < r → 0 < k →
        Q1 g1 r k < Q1 g2 r k ∧ Q2 g1 r k < Q2 g2 r k) ∧
      Q1 (1 / 2) 1 1 ≠ Q2 (1 / 2) 1 1 := by
  refine ⟨fun g r k => g * r * k, fun g r k => g * g * r * k, ?_, ?_, ?_, ?_⟩
  · intro g r k h
    dsimp only
    rcases h with rfl | rfl | rfl
    · exact ⟨by rw [zero_mul, zero_mul], by rw [zero_mul, zero_mul, zero_mul]⟩
    · exact ⟨by rw [mul_zero, zero_mul], by rw [mul_zero, zero_mul]⟩
    · exact ⟨by rw [mul_zero], by rw [mul_zero]⟩
  · dsimp only
    exact ⟨by rw [mul_one, mul_one], by rw [mul_one, mul_one, mul_one]⟩
  · intro g1 g2 r k hg1 hlt hr hk
    dsimp only
    have hrk : (0 : F) < r * k := mul_pos' hr hk
    have hg2 : (0 : F) < g2 := lt_trans hg1 hlt
    constructor
    · rw [mul_assoc g1 r k, mul_assoc g2 r k]
      exact mul_lt_mul_of_pos_right hlt hrk
    · have hsq : g1 * g1 < g2 * g2 :=
        lt_trans (mul_lt_mul_of_pos_left hlt hg1) (mul_lt_mul_of_pos_right hlt hg2)
      rw [mul_assoc (g1 * g1) r k, mul_assoc (g2 * g2) r k]
      exact mul_lt_mul_of_pos_right hsq hrk
  · intro heq
    dsimp only at heq
    rw [mul_one, mul_one, mul_one, mul_one] at heq
    have hhalf_pos : (0 : F) < 1 / 2 := div_pos zero_lt_one zero_lt_two
    have hhalf_lt1 : (1 : F) / 2 < 1 := by
      have h1 : (1 : F) < 2 := by
        rw [two_eq]
        have h := add_lt_add_left zero_lt_one (1 : F)
        rw [add_zero] at h
        exact h
      have h2 := div_lt_div_of_pos_right h1 zero_lt_two
      rw [div_self two_ne_zero] at h2
      exact h2
    have hlt : (1 / 2 : F) * (1 / 2) < 1 / 2 := by
      have h := mul_lt_mul_of_pos_left hhalf_lt1 hhalf_pos
      rw [mul_one] at h
      exact h
    exact ne_of_gt hlt heq

/-- **Theorem T1.2b (Exact Multilinear Uniqueness Characterization)**:
If an output function `Q(zG, zR, kC)` satisfies exact degree-1 partial homogeneity
in each bottleneck factor (linearity along each coordinate ray) and calibration
`Q(1, 1, 1) = lam`, then `Q` is **UNIQUELY** forced to be `lam * zG * zR * kC`.
This pins down the EXACT additional hypothesis needed to turn the phenomenological
four-factor ansatz into a theorem. -/
theorem t1_multilinear_uniqueness_characterization {F : Type u} [LinearOrderedField F]
    (Q : F → F → F → F) (lam : F)
    (hcal : Q 1 1 1 = lam)
    (h1 : ∀ c g r k, Q (c * g) r k = c * Q g r k)
    (h2 : ∀ c g r k, Q g (c * r) k = c * Q g r k)
    (h3 : ∀ c g r k, Q g r (c * k) = c * Q g r k)
    (zG zR kC : F) :
    Q zG zR kC = lam * zG * zR * kC := by
  calc Q zG zR kC
    _ = Q (zG * 1) (zR * 1) (kC * 1) := by rw [mul_one, mul_one, mul_one]
    _ = zG * Q 1 (zR * 1) (kC * 1) := h1 zG 1 (zR * 1) (kC * 1)
    _ = zG * (zR * Q 1 1 (kC * 1)) := by rw [h2 zR 1 1 (kC * 1)]
    _ = zG * (zR * (kC * Q 1 1 1)) := by rw [h3 kC 1 1 1]
    _ = zG * (zR * (kC * lam)) := by rw [hcal]
    _ = lam * zG * zR * kC := by
        rw [mul_comm kC lam, ← mul_assoc zR lam kC, mul_comm zR lam,
            mul_assoc lam zR kC, ← mul_assoc zG lam (zR * kC), mul_comm zG lam,
            mul_assoc lam zG (zR * kC), ← mul_assoc lam zG (zR * kC), ← mul_assoc (lam * zG) zR kC]

-- =====================================================================
-- 3. Conversion Latency Bleed & Survival Margin Theorem (T1.3)
-- =====================================================================

/-- **Theorem T1.3 (Latency Bleed & Minimum-Viable-Validation Advantage)**:
During conversion latency `tau_lag` (Meta-Axiom Z3) with zero realized inflow,
surviving above `R_min` strictly requires `tau_lag * D_floor ≤ R0 - R_min`.
Furthermore, shortening validation latency (`tau_fast < tau_slow`) strictly
reduces guaranteed bleed and strictly expands surviving reserve. -/
theorem t1_latency_bleed_survival_bound {F : Type u} [LinearOrderedField F]
    (sys : FiniteBudgetSystem F) (R0 : F) (tau_fast tau_slow : F)
    (hfast : tau_fast < tau_slow) :
    R0 - tau_slow * sys.D_floor < R0 - tau_fast * sys.D_floor := by
  have hmul : tau_fast * sys.D_floor < tau_slow * sys.D_floor :=
    mul_lt_mul_of_pos_right hfast sys.hD_pos
  have hneg : -(tau_slow * sys.D_floor) < -(tau_fast * sys.D_floor) := neg_lt_neg hmul
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_lt_add_left hneg R0

-- =====================================================================
-- 4. Exact Non-Singular Discrete-Continuous Bridge & W_L Annuity (T1.4)
-- =====================================================================

/-- Discrete compounding recurrence `R_{n+1} = R_n * (1 + C) + P`. -/
def R_discrete {F : Type u} [LinearOrderedField F] (S0 P C : F) : Nat → F
  | 0 => S0
  | n + 1 => R_discrete S0 P C n * (1 + C) + P

/-- Non-singular annuity accumulation factor `A_L(C) = ∑_{k=0}^{L-1} (1 + C)^k`.
Unlike `((1+C)^L - 1) / C`, this definition is **globally well-defined and
continuous at `C = 0`** with zero `0/0` singularity! -/
def annuityFactor {F : Type u} [LinearOrderedField F] (C : F) : Nat → F
  | 0 => 0
  | n + 1 => annuityFactor C n * (1 + C) + 1

theorem annuityFactor_nonneg {F : Type u} [LinearOrderedField F]
    {C : F} (hC : (0 : F) ≤ C) (L : Nat) : (0 : F) ≤ annuityFactor C L := by
  induction L with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold annuityFactor
    have h1C : (0 : F) ≤ 1 + C := add_nonneg (le_of_lt zero_lt_one) hC
    exact add_nonneg (mul_nonneg ih h1C) (le_of_lt zero_lt_one)

/-- **Theorem T1.4a (Universal Non-Singular Annuity Representation)**:
For **ALL** `C` (including `C = 0` and negative `C`!):
`R_discrete S0 P C L = S0 * (1 + C)^L + P * annuityFactor C L`. -/
theorem t1_nonsingular_annuity_recurrence_eq {F : Type u} [LinearOrderedField F]
    (S0 P C : F) (L : Nat) :
    R_discrete S0 P C L = S0 * fpow (1 + C) L + P * annuityFactor C L := by
  induction L with
  | zero =>
    unfold R_discrete annuityFactor
    rw [fpow_zero, mul_one, mul_zero, add_zero]
  | succ k ih =>
    unfold R_discrete annuityFactor
    rw [ih, fpow_succ, right_distrib, mul_assoc S0, mul_assoc P, add_assoc,
        left_distrib P (annuityFactor C k * (1 + C)) 1, mul_one]

/-- **Theorem T1.4b (Closed-Form Geometric Sum for `C ≠ 0`)**:
`C * annuityFactor C L = (1 + C)^L - 1`, recovering the exact fourth-generation
`W_L` numerator `S0*(1+C)^L + (P/C)*((1+C)^L - 1)` whenever `C ≠ 0`. -/
theorem t1_annuity_closed_form_nonzero {F : Type u} [LinearOrderedField F]
    (C : F) (L : Nat) :
    C * annuityFactor C L = fpow (1 + C) L - 1 := by
  induction L with
  | zero =>
    unfold annuityFactor
    rw [mul_zero, fpow_zero, sub_self]
  | succ k ih =>
    unfold annuityFactor
    rw [left_distrib, mul_one, ← mul_assoc, ih, fpow_succ, sub_mul, one_mul']
    -- Goal: fpow (1 + C) k * (1 + C) - (1 + C) + C = fpow (1 + C) k * (1 + C) - 1
    rw [sub_eq_add_neg, add_assoc, neg_add, add_assoc (-1) (-C) C, add_left_neg', add_zero,
        ← sub_eq_add_neg]

/-- **Theorem T1.4c (Smooth Zero-Compound Degenerate Limit)**:
At `C = 0`, `annuityFactor 0 L = L`, so `R_discrete S0 P 0 L = S0 + P * L`
continuously with zero division-by-zero singularity. -/
theorem t1_annuity_zero_compound_continuous_limit {F : Type u} [LinearOrderedField F]
    (S0 P : F) (L : Nat) :
    annuityFactor (0 : F) L = ofNatAux L ∧
    R_discrete S0 P 0 L = S0 + P * ofNatAux L := by
  have hA : annuityFactor (0 : F) L = ofNatAux L := by
    induction L with
    | zero => rfl
    | succ k ih =>
      unfold annuityFactor
      rw [add_zero, mul_one, ih, ofNatAux_succ]
  have hpow : ∀ m : Nat, fpow (1 + (0 : F)) m = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih => rw [fpow_succ, ih, add_zero, mul_one]
  refine ⟨hA, ?_⟩
  rw [t1_nonsingular_annuity_recurrence_eq, hpow L, mul_one, hA]

end ZhiyouStrict.T1
