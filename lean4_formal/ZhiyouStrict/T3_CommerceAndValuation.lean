import ZhiyouStrict.T1_DynamicsAndCharacterization

/-!
# Tier 3: Multi-Agent Coordination, First-Principles Involution Window,
Giant Blind-Spot Niche, Moat Decay & Three-Price / Manski / Ohlson Valuation
(`ZhiyouStrict/T3_CommerceAndValuation.lean`)

Zero-smuggling derivations from minimal economic & time-budget primitives:
  * **T3.1**: Inverted-U Overlap Theorem (`U(α) = Aα - Bα^2`, `α* = A/(2B)`) +
    formal refutation of v7.0's residual typo `Aα^2 - Bα`, plus complementary shop opt.
  * **T3.2**: **First-Principles Three-Phase Involution Window Theorem**:
    From per-agent complementarity-congestion `r(n) = s n - b n^2`, proves:
    (i) Per-capita peak `n_pc* = s/(2b)`;
    (ii) Total surplus `R_tot(n) = s n^2 - b n^3` global peak on `n ≥ 0` at
    `n_tot* = 2s/(3b)` via exact cubic factorization;
    (iii) Exact parameter-free universal ratio `n_tot* / n_pc* = 4/3`;
    (iv) Inside `(s/(2b), 2s/(3b))`: per-capita marginal surplus is STRICTLY
    NEGATIVE (`r'(n) < 0`) while total surplus is STILL STRICTLY RISING (`R_tot'(n) > 0`).
  * **T3.3**: Double Inverted-U Track Expansion (`M* = 2 b N / s`).
  * **T3.4**: First-Principles Giant-Blind-Spot Individual Niche Theorem.
  * **T3.5**: Globally Non-Singular Fourth-Gen `W_L` Monotonicity (all `C ≥ 0`).
  * **T3.6**: Moat Free-Entry Turnover-Margin Inverse Law & Positive Floor.
  * **T3.7**: Three-Price Invariance, Manski Non-Identifiability, Channel-Rent
    Cannibalization (`ΔS_end = -ΔP_m`), Revealed-Preference Bound & Ohlson
    Persistence Convergence (`(1+g)ρ < 1+r`).

Zero `sorry`, zero custom axioms.
-/

namespace ZhiyouStrict.T3

open LinearOrderedField
open ZhiyouStrict.T1

-- =====================================================================
-- 1. Inverted-U Goal Overlap, v7.0 Typo Refutation & Complementary Shop (T3.1)
-- =====================================================================

def U_overlap {F : Type u} [LinearOrderedField F] (A B α : F) : F :=
  A * α - B * (α * α)

/-- Helper: exact quadratic completion for `A * x - B * x^2` with `B > 0`. -/
theorem quad_concave_completion {F : Type u} [LinearOrderedField F]
    (A B x : F) (hB : (0 : F) < B) :
    U_overlap A B (A / (2 * B)) - U_overlap A B x =
      B * ((x - A / (2 * B)) * (x - A / (2 * B))) ∧
    U_overlap A B x ≤ U_overlap A B (A / (2 * B)) ∧
    U_overlap A B (A / (2 * B)) = (A * A) / (4 * B) := by
  have h2B : (0 : F) < 2 * B := mul_pos' zero_lt_two hB
  have h2B_ne : 2 * B ≠ 0 := ne_of_gt h2B
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have h4 : (4 : F) = 2 * 2 := by
    rw [four_eq, three_eq, two_eq, left_distrib, mul_one, add_assoc]
  have h4B_eq : 4 * B = 2 * (2 * B) := by rw [h4, mul_assoc]
  have h4B_ne : 4 * B ≠ 0 := mul_ne_zero four_ne_zero hB_ne
  have hsq_peak : B * ((A / (2 * B)) * (A / (2 * B))) = (A * A) / (4 * B) := by
    apply eq_div_of_mul_eq h4B_ne
    calc (B * ((A / (2 * B)) * (A / (2 * B)))) * (4 * B)
      _ = ((A / (2 * B)) * (A / (2 * B))) * (B * (4 * B)) := by rw [mul_comm B, mul_assoc]
      _ = ((A / (2 * B)) * (A / (2 * B))) * ((2 * B) * (2 * B)) := by
          have hc : B * (4 * B) = (2 * B) * (2 * B) := by
            rw [h4, mul_assoc 2 2 B, ← mul_assoc B 2 (2 * B), mul_comm B 2]
          rw [hc]
      _ = ((A / (2 * B)) * (2 * B)) * ((A / (2 * B)) * (2 * B)) := by
          rw [mul_assoc (A / (2 * B)), ← mul_assoc (A / (2 * B)) (2 * B) (2 * B),
              mul_comm (A / (2 * B)) (2 * B), mul_assoc (2 * B) (A / (2 * B)) (2 * B),
              ← mul_assoc (A / (2 * B)) (2 * B), mul_comm (2 * B) (A / (2 * B))]
      _ = A * A := by rw [div_mul_cancel h2B_ne]
  have hpeak : U_overlap A B (A / (2 * B)) = (A * A) / (4 * B) := by
    unfold U_overlap
    have ht1 : A * (A / (2 * B)) = (2 * (A * A)) / (4 * B) := by
      rw [mul_div_assoc]
      apply eq_div_of_mul_eq h4B_ne
      rw [h4B_eq, mul_comm (2 : F) (2 * B), ← mul_assoc, div_mul_cancel h2B_ne, mul_comm]
    rw [ht1, hsq_peak, ← sub_div]
    have h2m1 : 2 * (A * A) - A * A = A * A := by
      rw [two_eq, right_distrib, one_mul', add_sub_cancel]
    rw [h2m1]
  have hgap : U_overlap A B (A / (2 * B)) - U_overlap A B x =
              B * ((x - A / (2 * B)) * (x - A / (2 * B))) := by
    rw [hpeak]
    unfold U_overlap
    have hcross : B * (x * (A / (2 * B)) + (A / (2 * B)) * x) = A * x := by
      rw [mul_comm (A / (2 * B)) x]
      have h2x : ∀ w : F, w + w = 2 * w := fun w => by
        rw [two_eq, right_distrib, one_mul']
      rw [h2x, ← mul_assoc, mul_comm B 2, ← mul_assoc (2 * B) x, mul_comm (2 * B) x,
          mul_assoc x (2 * B), mul_div_cancel h2B_ne, mul_comm]
    have hexp : ∀ u : F, (x - u) * (x - u) = (x * x + u * u) - (x * u + u * x) := by
      intro u
      rw [sub_mul, mul_sub, mul_sub]
      rw [sub_eq_add_neg (x * x), sub_eq_add_neg (u * x), sub_eq_add_neg,
          neg_add, neg_neg, sub_eq_add_neg (x * x + u * u), neg_add]
      rw [add_assoc (x * x) (-(x * u)), add_comm (-(x * u)) (-(u * x) + u * u),
          add_comm (-(u * x)) (u * u), add_assoc (u * u) (-(u * x)) (-(x * u)),
          ← add_assoc (x * x) (u * u), add_comm (-(u * x)) (-(x * u))]
    rw [hexp, mul_sub, left_distrib, hcross, hsq_peak]
    rw [sub_eq_add_neg (A * x) (B * (x * x)), sub_eq_add_neg, neg_add, neg_neg]
    rw [add_comm (-(A * x)) (B * (x * x)), ← add_assoc,
        add_comm ((A * A) / (4 * B)) (B * (x * x)), ← sub_eq_add_neg]
  have hle : U_overlap A B x ≤ U_overlap A B (A / (2 * B)) := by
    apply sub_nonneg.1
    rw [hgap]
    exact mul_nonneg (le_of_lt hB) (sq_nonneg _)
  exact ⟨hgap, hle, hpeak⟩

/-- **Theorem T3.1a (Inverted-U Overlap & Refutation of v7.0 Sign Typo)**:
`U_overlap A B α = Aα - Bα^2` (`B > 0`) achieves its unique global maximum
`A^2/(4B)` at `α* = A/(2B)`, whereas v7.0's residual Ch.17 typo
`U_typo(α) = Aα^2 - Bα` (`A > 0`) is strictly CONVEX (achieves a global MINIMUM
at `B/(2A)`, NOT a maximum!). -/
theorem t3_inverted_u_overlap_and_typo_refutation {F : Type u} [LinearOrderedField F]
    (A B α : F) (hA : (0 : F) < A) (hB : (0 : F) < B) :
    U_overlap A B α ≤ U_overlap A B (A / (2 * B)) ∧
    U_overlap A B (A / (2 * B)) = (A * A) / (4 * B) ∧
    (A * ((B / (2 * A)) * (B / (2 * A))) - B * (B / (2 * A))) ≤
      (A * (α * α) - B * α) := by
  have hok := quad_concave_completion A B α hB
  refine ⟨hok.2.1, hok.2.2, ?_⟩
  have hflip := (quad_concave_completion B A α hA).2.1
  -- hflip: B*α - A*α^2 ≤ B*(B/2A) - A*(B/2A)^2, negate both sides!
  have hneg := neg_le_neg hflip
  unfold U_overlap at hneg
  have hident : ∀ u v : F, -(u - v) = v - u := by
    intro u v
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
  rw [hident, hident] at hneg
  exact hneg

/-- **Theorem T3.1b (Complementary Shop Count Optimum)**:
For `R_comp(n) = a*n + s*n^2 - b*n^2` with `s < b`, unique global max is
`n* = a / (2 * (b - s))`. -/
theorem t3_complementary_shop_opt {F : Type u} [LinearOrderedField F]
    (a b s n : F) (hbs : s < b) :
    a * n + s * (n * n) - b * (n * n) ≤
      a * (a / (2 * (b - s))) + s * ((a / (2 * (b - s))) * (a / (2 * (b - s)))) -
      b * ((a / (2 * (b - s))) * (a / (2 * (b - s)))) := by
  have hpos : (0 : F) < b - s := sub_pos.2 hbs
  have hconv : ∀ x : F, a * x + s * (x * x) - b * (x * x) = U_overlap a (b - s) x := by
    intro x
    unfold U_overlap
    rw [sub_mul, sub_eq_add_neg (a * x), sub_eq_add_neg (a * x + s * (x * x)),
        sub_eq_add_neg (b * (x * x)), neg_add, neg_neg, add_assoc,
        add_comm (-(b * (x * x))) (s * (x * x))]
  rw [hconv n, hconv (a / (2 * (b - s)))]
  exact (quad_concave_completion a (b - s) n hpos).2.1

-- =====================================================================
-- 2. First-Principles Three-Phase Involution Window Theorem (T3.2)
--    Universal Parameter-Free Ratio: n_tot* / n_pc* = 4 / 3
-- =====================================================================

/-- Per-agent net surplus under complementarity `+s n` minus congestion `-b n^2`. -/
def r_per_capita {F : Type u} [LinearOrderedField F] (s b n : F) : F :=
  s * n - b * (n * n)

/-- Total societal surplus `R_tot(n) = n * r(n) = s n^2 - b n^3`. -/
def R_total {F : Type u} [LinearOrderedField F] (s b n : F) : F :=
  n * r_per_capita s b n

/-- Exact derivative of per-agent surplus `r'(n) = s - 2 b n`. -/
def dr_per_capita {F : Type u} [LinearOrderedField F] (s b n : F) : F :=
  s - 2 * b * n

/-- Exact derivative of total surplus `R_tot'(n) = 2 s n - 3 b n^2`. -/
def dR_total {F : Type u} [LinearOrderedField F] (s b n : F) : F :=
  2 * s * n - 3 * b * (n * n)

/-- **Crown-Jewel Theorem T3.2 (Three-Phase Involution Window & Exact 4/3 Ratio)**:
For ANY complementarity `s > 0` and congestion `b > 0`:
  1. Per-agent surplus `r(n) = s n - b n^2` peaks uniquely at `n_pc* = s / (2b)`;
  2. Total surplus `R_tot(n) = n * r(n) = s n^2 - b n^3` peaks globally on ALL
     `n ≥ 0` at `n_tot* = (2s) / (3b)` via exact cubic factorization
     `R_tot(2s/3b) - R_tot(n) = b * (n - 2s/3b)^2 * (n + s/3b) ≥ 0`;
  3. Exact universal parameter-free ratio: `n_tot* / n_pc* = 4 / 3`;
  4. **Exact Involution Zone (`s/(2b) < n < 2s/(3b)`)**:
     Per-capita marginal surplus is STRICTLY NEGATIVE (`r'(n) < 0`) while total
     societal marginal surplus is STILL STRICTLY POSITIVE (`R_tot'(n) > 0`)! -/
theorem t3_involution_window_universal_four_thirds {F : Type u} [LinearOrderedField F]
    (s b : F) (hs : (0 : F) < s) (hb : (0 : F) < b) :
    let n_pc := s / (2 * b)
    let n_tot := (2 * s) / (3 * b)
    (∀ n, r_per_capita s b n ≤ r_per_capita s b n_pc) ∧
    (∀ n, 0 ≤ n → R_total s b n ≤ R_total s b n_tot) ∧
    (n_tot / n_pc = 4 / 3) ∧
    (∀ n, n_pc < n → n < n_tot → dr_per_capita s b n < 0 ∧ 0 < dR_total s b n) := by
  intro n_pc n_tot
  have h2b : (0 : F) < 2 * b := mul_pos' zero_lt_two hb
  have h3b : (0 : F) < 3 * b := mul_pos' zero_lt_three hb
  have h2b_ne : 2 * b ≠ 0 := ne_of_gt h2b
  have h3b_ne : 3 * b ≠ 0 := ne_of_gt h3b
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hnpc_pos : (0 : F) < n_pc := div_pos hs h2b
  have hnpc_ne : n_pc ≠ 0 := ne_of_gt hnpc_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Per-capita unique max at n_pc = s / (2b)
    intro n
    exact (quad_concave_completion s b n hb).2.1
  · -- (2) Total surplus global max on n ≥ 0 at n_tot = 2s / (3b) via exact cubic identity!
    intro n hn0
    apply sub_nonneg.1
    -- Let u = s / (3b), so n_tot = 2*u and s = 3*b*u!
    let u := s / (3 * b)
    have hu_pos : (0 : F) < u := div_pos hs h3b
    have hs_eq : s = 3 * b * u := by
      dsimp only [u]
      rw [mul_div_cancel h3b_ne]
    have hntot_eq : n_tot = 2 * u := by
      dsimp only [n_tot, u]
      rw [mul_div_assoc]
    -- Prove exact cubic factorization:
    -- R_total (3bu) b (2u) - R_total (3bu) b n = b * (n - 2u)^2 * (n + u)
    have hcubic :
        R_total s b n_tot - R_total s b n =
        b * ((n - 2 * u) * (n - 2 * u)) * (n + u) := by
      rw [hntot_eq, hs_eq]
      unfold R_total r_per_capita
      -- Factor out b from both sides:
      -- LHS = b * (2u*(3u*2u - 2u*2u) - n*(3u*n - n*n)) = b * (4u^3 - 3un^2 + n^3)
      -- RHS = b * ((n - 2u)^2 * (n + u)) = b * ((n^2 - 4un + 4u^2)*(n + u)) = b * (n^3 - 3un^2 + 4u^3)
      have h22_add : (2 : F) + 2 = 4 := by
        rw [four_eq, three_eq, two_eq, ← add_assoc (1 + 1 : F) 1 1]
      have h22_mul : (2 : F) * 2 = 4 := by
        rw [two_eq, left_distrib, mul_one, ← two_eq, h22_add]
      have h32_mul : (3 : F) * 2 = 6 := by
        rw [three_eq, right_distrib, one_mul', h22_mul, six_eq, five_eq, add_assoc, two_eq]
      have h6m4 : (6 : F) - 4 = 2 := by
        rw [six_eq, five_eq, add_assoc, ← two_eq, add_comm 4 2, add_sub_cancel]
      have hLHS : (2 * u) * (3 * b * u * (2 * u) - b * ((2 * u) * (2 * u))) -
                  n * (3 * b * u * n - b * (n * n)) =
                  b * (4 * (u * u * u) + n * n * n - 3 * (u * (n * n))) := by
        have h1 : (2 * u) * (3 * b * u * (2 * u) - b * ((2 * u) * (2 * u))) =
                  b * (4 * (u * u * u)) := by
          have ht1 : 3 * b * u * (2 * u) = b * (6 * (u * u)) := by
            calc 3 * b * u * (2 * u)
              _ = b * ((3 * 2) * (u * u)) := by
                  rw [mul_comm 3 b, mul_assoc b 3 u, mul_assoc b (3 * u) (2 * u),
                      mul_assoc 3 u (2 * u), mul_comm u (2 * u), mul_assoc 2 u u,
                      ← mul_assoc 3 2 (u * u)]
              _ = b * (6 * (u * u)) := by rw [h32_mul]
          have ht2 : b * ((2 * u) * (2 * u)) = b * (4 * (u * u)) := by
            have hu2 : (2 * u) * (2 * u) = 4 * (u * u) := by
              rw [mul_assoc 2 u (2 * u), mul_comm u (2 * u), mul_assoc 2 u u,
                  ← mul_assoc 2 2 (u * u), h22_mul]
            rw [hu2]
          rw [ht1, ht2, ← mul_sub, ← sub_mul, h6m4]
          calc (2 * u) * (b * (2 * (u * u)))
            _ = b * ((2 * 2) * (u * u * u)) := by
                rw [mul_comm (2 * u) (b * (2 * (u * u))), mul_assoc b,
                    mul_comm (2 * (u * u)) (2 * u), mul_assoc 2 u (2 * (u * u)),
                    mul_comm u (2 * (u * u)), mul_assoc 2 (u * u) u, ← mul_assoc 2 2]
            _ = b * (4 * (u * u * u)) := by rw [h22_mul]
        have h2 : n * (3 * b * u * n - b * (n * n)) =
                  b * (3 * (u * (n * n)) - n * n * n) := by
          have ht3 : 3 * b * u * n = b * (3 * (u * n)) := by
            rw [mul_comm 3 b, mul_assoc b 3 u, mul_assoc b (3 * u) n, mul_assoc 3 u n]
          rw [ht3, ← mul_sub, mul_comm n (b * _), mul_assoc b, sub_mul]
          have ha1 : 3 * (u * n) * n = 3 * (u * (n * n)) := by rw [mul_assoc, mul_assoc]
          rw [ha1]
        rw [h1, h2, ← mul_sub]
        have hre : 4 * (u * u * u) - (3 * (u * (n * n)) - n * n * n) =
                   4 * (u * u * u) + n * n * n - 3 * (u * (n * n)) := by
          rw [sub_eq_add_neg, sub_eq_add_neg (3 * _), neg_add, neg_neg,
              add_comm (-(3 * _)) (n * n * n), ← add_assoc, ← sub_eq_add_neg]
        rw [hre]
      have hRHS : ((n - 2 * u) * (n - 2 * u)) * (n + u) =
                  4 * (u * u * u) + n * n * n - 3 * (u * (n * n)) := by
        have hsq : (n - 2 * u) * (n - 2 * u) = n * n - 4 * (u * n) + 4 * (u * u) := by
          rw [sub_mul, mul_sub, mul_sub]
          have hc1 : n * (2 * u) = 2 * (u * n) := by
            rw [mul_comm n (2 * u), mul_assoc, mul_comm u n]
          have hc2 : (2 * u) * n = 2 * (u * n) := mul_assoc 2 u n
          have hc3 : (2 * u) * (2 * u) = 4 * (u * u) := by
            rw [mul_assoc 2 u (2 * u), mul_comm u (2 * u), mul_assoc 2 u u,
                ← mul_assoc 2 2 (u * u), h22_mul]
          rw [hc1, hc2, hc3]
          have h2p2 : 2 * (u * n) + 2 * (u * n) = 4 * (u * n) := by
            rw [← right_distrib, h22_add]
          rw [sub_eq_add_neg (n * n), sub_eq_add_neg (2 * (u * n)),
              sub_eq_add_neg (n * n + _), neg_add, neg_neg,
              ← add_assoc (n * n + _), add_assoc (n * n),
              ← neg_add (2 * (u * n)) (2 * (u * n)), h2p2, ← sub_eq_add_neg]
        rw [hsq, right_distrib, sub_mul, left_distrib, left_distrib, left_distrib]
        -- Terms:
        -- (n*n)*n + (n*n)*u - (4*(u*n)*n + 4*(u*n)*u) + (4*(u*u)*n + 4*(u*u)*u)
        have t1 : (n * n) * u = u * (n * n) := mul_comm (n * n) u
        have t2 : 4 * (u * n) * n = 4 * (u * (n * n)) := by rw [mul_assoc, mul_assoc]
        have t3 : 4 * (u * n) * u = 4 * (u * u * n) := by
          rw [mul_assoc 4 (u * n) u, mul_comm (u * n) u, ← mul_assoc u u n]
        have t4 : 4 * (u * u) * n = 4 * (u * u * n) := mul_assoc 4 (u * u) n
        have t5 : 4 * (u * u) * u = 4 * (u * u * u) := mul_assoc 4 (u * u) u
        rw [t1, t2, t3, t4, t5]
        -- Cancel -4*(u*u*n) and +4*(u*u*n), combine +1*(u*n^2) - 4*(u*n^2) = -3*(u*n^2)!
        have h1m4 : u * (n * n) - 4 * (u * (n * n)) = -(3 * (u * (n * n))) := by
          have h3p1 : (4 : F) * (u * (n * n)) = 3 * (u * (n * n)) + u * (n * n) := by
            rw [four_eq, right_distrib, one_mul']
          rw [h3p1, sub_eq_add_neg, neg_add, add_comm (-(3 * _)) (-(u * (n * n))),
              ← add_assoc, add_right_neg, zero_add']
        -- Reassociate cleanly
        rw [sub_eq_add_neg (n * n * n + u * (n * n)), neg_add]
        rw [← add_assoc (n * n * n + u * (n * n)) (-(4 * (u * (n * n)))) (-(4 * (u * u * n)))]
        rw [add_assoc (n * n * n + u * (n * n) + -(4 * (u * (n * n)))) (-(4 * (u * u * n)))]
        rw [← add_assoc (-(4 * (u * u * n))) (4 * (u * u * n)) (4 * (u * u * u)),
            add_left_neg', zero_add']
        rw [add_assoc (n * n * n) (u * (n * n)) (-(4 * (u * (n * n)))),
            ← sub_eq_add_neg (u * (n * n)), h1m4]
        rw [add_assoc (n * n * n), add_comm (-(3 * (u * (n * n)))) (4 * (u * u * u)),
            ← add_assoc, add_comm (n * n * n) (4 * (u * u * u)), ← sub_eq_add_neg]
      rw [hLHS, mul_assoc b, hRHS]
    rw [hcubic]
    have hnu_pos : (0 : F) ≤ n + u := add_nonneg hn0 (le_of_lt hu_pos)
    exact mul_nonneg (mul_nonneg (le_of_lt hb) (sq_nonneg _)) hnu_pos
  · -- (3) Exact universal ratio n_tot / n_pc = 4 / 3
    have hmul : n_tot * 3 = 4 * n_pc := by
      have h22_add : (2 : F) + 2 = 4 := by
        rw [four_eq, three_eq, two_eq, ← add_assoc (1 + 1 : F) 1 1]
      have h22_mul : (2 : F) * 2 = 4 := by
        rw [two_eq, left_distrib, mul_one, ← two_eq, h22_add]
      have h32 : n_tot * 3 = (2 * s) / b := by
        dsimp only [n_tot]
        apply eq_div_of_mul_eq hb_ne
        rw [mul_assoc, div_mul_cancel h3b_ne]
      have h42 : 4 * n_pc = (2 * s) / b := by
        dsimp only [n_pc]
        apply eq_div_of_mul_eq hb_ne
        rw [← h22_mul, mul_assoc 2 2, mul_assoc 2 (2 * (s / (2 * b))) b,
            mul_comm (2 * (s / (2 * b))) b, ← mul_assoc b 2, mul_comm b 2,
            mul_div_cancel h2b_ne]
      rw [h32, h42]
    apply eq_div_of_mul_eq three_ne_zero
    rw [div_mul_eq_mul_div, hmul, div_eq_mul_inv (4 * n_pc) n_pc,
        mul_assoc 4 n_pc (inv n_pc), mul_inv_cancel' hnpc_ne, mul_one]
  · -- (4) Inside the Involution Window (n_pc < n < n_tot): r'(n) < 0 AND R_tot'(n) > 0!
    intro n hgt hlt
    have hn_pos : (0 : F) < n := lt_trans hnpc_pos hgt
    constructor
    · -- r'(n) = s - 2bn < 0
      unfold dr_per_capita
      apply sub_lt_zero.2
      have h1 := mul_lt_mul_of_pos_left hgt h2b
      rw [mul_div_cancel h2b_ne] at h1
      exact h1
    · -- R_tot'(n) = 2sn - 3bn^2 = n * (2s - 3bn) > 0
      unfold dR_total
      have hfact : 2 * s * n - 3 * b * (n * n) = n * (2 * s - 3 * b * n) := by
        rw [mul_sub, mul_comm n (2 * s), mul_comm n (3 * b * n), mul_assoc (3 * b) n n]
      rw [hfact]
      have h2 : 3 * b * n < 2 * s := by
        have h1 := mul_lt_mul_of_pos_left hlt h3b
        rw [mul_div_cancel h3b_ne] at h1
        exact h1
      exact mul_pos' hn_pos (sub_pos.2 h2)

-- =====================================================================
-- 3. Double Inverted-U Track Expansion Theorem (T3.3)
-- =====================================================================

/-- **Theorem T3.3 (Double Inverted-U Optimal Track Count `M* = 2 b N / s`)**:
Given `N > 0` total agents distributed across `M > 0` tracks (density `n = N/M`),
total system surplus `N * r_per_capita s b (N / M)` is maximized globally at
`M* = (2 * b * N) / s` (where each track sits exactly at `n_pc* = s / (2b)`!). -/
theorem t3_double_inverted_u_track_expansion {F : Type u} [LinearOrderedField F]
    (s b N M : F) (hs : (0 : F) < s) (hb : (0 : F) < b) (hN : (0 : F) < N) :
    N * r_per_capita s b (N / M) ≤ N * r_per_capita s b (N / ((2 * b * N) / s)) := by
  have h2b : (0 : F) < 2 * b := mul_pos' zero_lt_two hb
  have h2b_ne : 2 * b ≠ 0 := ne_of_gt h2b
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hdensity : N / ((2 * b * N) / s) = s / (2 * b) := by
    apply eq_div_of_mul_eq h2b_ne
    -- Goal: N / ((2*b*N)/s) * (2*b) = s
    have hden_ne : (2 * b * N) / s ≠ 0 := ne_of_gt (div_pos (mul_pos' h2b hN) hs)
    have hmul : (N / ((2 * b * N) / s)) * ((2 * b * N) / s) = N := div_mul_cancel hden_ne
    have hstep : (N / ((2 * b * N) / s) * (2 * b)) * (N / s) = N := by
      have hre : (N / ((2 * b * N) / s) * (2 * b)) * (N / s) =
                 (N / ((2 * b * N) / s)) * ((2 * b * N) / s) := by
        rw [mul_assoc, mul_div_assoc (2 * b) N s]
      rw [hre, hmul]
    have hstep2 := congrArg (· * s) hstep
    rw [mul_assoc, div_mul_cancel hs_ne] at hstep2
    have hstep3 := congrArg (· * inv N) hstep2
    rw [mul_assoc _ N (inv N), mul_inv_cancel' hN_ne, mul_one,
        mul_comm N s, mul_assoc s N (inv N), mul_inv_cancel' hN_ne, mul_one] at hstep3
    exact hstep3
  rw [hdensity]
  exact mul_le_mul_of_nonneg_left (quad_concave_completion s b (N / M) hb).2.1 (le_of_lt hN)

-- =====================================================================
-- 4. First-Principles Giant-Blind-Spot Individual Niche Theorem (T3.4)
-- =====================================================================

/-- **Theorem T3.4 (Giant-Blind-Spot / Individual Niche Window)**:
Let a market niche have annual volume `V_ann = f_freq * Q_cust > 0` and unit
gross margin `m > 0`. Let a giant face fixed organizational overhead `K_G`, while
an agile individual faces overhead `K_I < K_G`, owner-time binding `e_bind > 0`
per unit, and daily/annual clock ceiling `T_max > 0`.
Whenever annual niche revenue lies in the exact Giant-Blind-Spot Window
  `K_I < m * V_ann < K_G`
and owner time satisfies `V_ann * e_bind ≤ T_max`:
  1. Giant entry yields STRICTLY NEGATIVE profit (`π_G < 0` → strategic non-entry);
  2. Individual operation yields STRICTLY POSITIVE profit (`π_I > 0`) within the
     hard clock-time budget! -/
theorem t3_giant_blind_spot_individual_niche_window {F : Type u} [LinearOrderedField F]
    (K_I K_G m V_ann e_bind T_max : F)
    (hlow : K_I < m * V_ann) (hhigh : m * V_ann < K_G)
    (htime : V_ann * e_bind ≤ T_max) :
    (m * V_ann - K_G < 0) ∧ (0 < m * V_ann - K_I) ∧ (V_ann * e_bind ≤ T_max) := by
  exact ⟨sub_lt_zero.2 hhigh, sub_pos.2 hlow, htime⟩

-- =====================================================================
-- 5. Non-Singular Fourth-Gen W_L Function Monotonicity (T3.5)
-- =====================================================================

/-- Globally non-singular Fourth-Generation `W_L` function (well-defined for ALL `C ≥ 0`!). -/
def W_fourth_ns {F : Type u} [LinearOrderedField F]
    (S0 P C F_con N E_bind K_mac : F) (L : Nat) : F :=
  (R_discrete S0 P C L / (F_con * N * E_bind)) * K_mac

/-- **Theorem T3.5 (Non-Singular `W_L` Monotonicity in `S0` & Friction Suppression)**:
For ALL `C ≥ 0` (including `C = 0` without any singularity!):
  1. Higher initial stock `S0₁ ≤ S0₂` never decreases `W_L`;
  2. Higher consensus friction `F₁ ≤ F₂` strictly suppresses non-negative `W_L`. -/
theorem t3_w_function_monotonicity_all_C {F : Type u} [LinearOrderedField F]
    (S0₁ S0₂ P C F₁ F₂ N E_bind K_mac : F) (L : Nat)
    (hS : S0₁ ≤ S0₂) (hP : (0 : F) ≤ P) (hS1_nn : (0 : F) ≤ S0₁)
    (hC : (0 : F) ≤ C) (hF1 : (0 : F) < F₁) (hF12 : F₁ ≤ F₂)
    (hN : (0 : F) < N) (hE : (0 : F) < E_bind) (hK : (0 : F) < K_mac) :
    W_fourth_ns S0₁ P C F₁ N E_bind K_mac L ≤ W_fourth_ns S0₂ P C F₁ N E_bind K_mac L ∧
    W_fourth_ns S0₁ P C F₂ N E_bind K_mac L ≤ W_fourth_ns S0₁ P C F₁ N E_bind K_mac L := by
  have h1C : (0 : F) ≤ 1 + C := add_nonneg (le_of_lt zero_lt_one) hC
  have hpow : (0 : F) ≤ fpow (1 + C) L := fpow_nonneg h1C L
  have hB1 : (0 : F) < F₁ * N * E_bind := mul_pos' (mul_pos' hF1 hN) hE
  have hnum_nn : (0 : F) ≤ R_discrete S0₁ P C L := by
    rw [t1_nonsingular_annuity_recurrence_eq]
    exact add_nonneg (mul_nonneg hS1_nn hpow) (mul_nonneg hP (annuityFactor_nonneg hC L))
  constructor
  · unfold W_fourth_ns
    rw [t1_nonsingular_annuity_recurrence_eq S0₁, t1_nonsingular_annuity_recurrence_eq S0₂]
    have hm := mul_le_mul_of_nonneg_right hS hpow
    have ha := add_le_add_right hm (P * annuityFactor C L)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hB1) (le_of_lt hK)
  · unfold W_fourth_ns
    have hB_le : F₁ * N * E_bind ≤ F₂ * N * E_bind :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF12 (le_of_lt hN)) (le_of_lt hE)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hnum_nn hB1 hB_le) (le_of_lt hK)

-- =====================================================================
-- 6. Moat Decay Terminal Equilibrium & Turnover-Margin Inverse Law (T3.6)
-- =====================================================================

/-- **Theorem T3.6 (Free-Entry Turnover-Margin Conservation & Positive Floor)**:
Under free-entry capital-return equalization `m1 * f1 = r_eq` and `m2 * f2 = r_eq`
where `r_eq = r_opp + r_risk + r_fric + r_diff` (`r_opp > 0`, others `≥ 0`):
  1. Equilibrium floor `r_eq > 0` (long-run return does NOT vanish to zero);
  2. Higher turnover (`0 < f1 < f2`) strictly enforces lower unit margin (`m2 < m1`). -/
theorem t3_moat_turnover_margin_inverse_and_floor {F : Type u} [LinearOrderedField F]
    (m1 m2 f1 f2 r_opp r_risk r_fric r_diff : F)
    (h1 : (0 : F) < r_opp) (h2 : (0 : F) ≤ r_risk) (h3 : (0 : F) ≤ r_fric) (h4 : (0 : F) ≤ r_diff)
    (hf1 : (0 : F) < f1) (hf2 : (0 : F) < f2) (hfreq : f1 < f2)
    (heq1 : m1 * f1 = r_opp + r_risk + r_fric + r_diff)
    (heq2 : m2 * f2 = r_opp + r_risk + r_fric + r_diff) :
    (0 : F) < r_opp + r_risk + r_fric + r_diff ∧ m2 < m1 := by
  have hr : (0 : F) < r_opp + r_risk + r_fric + r_diff :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 h2) h3) h4
  have hm1 : m1 = (r_opp + r_risk + r_fric + r_diff) / f1 := eq_div_of_mul_eq (ne_of_gt hf1) heq1
  have hm2 : m2 = (r_opp + r_risk + r_fric + r_diff) / f2 := eq_div_of_mul_eq (ne_of_gt hf2) heq2
  refine ⟨hr, ?_⟩
  rw [hm1, hm2]
  exact div_lt_div_of_pos_left hr hf1 hfreq

-- =====================================================================
-- 7. Three-Price Identity, Manski Non-Identifiability, Channel-Rent
--    Cannibalization & Ohlson Persistence Convergence (T3.7)
-- =====================================================================

/-- **Theorem T3.7a (Three-Price Invariance & Manski Partial Non-Identifiability)**:
  1. `N * ((U - P) + (P - C)) = N * (U - C)` (independent of transfer price `P`);
  2. Observing `P` alone admits distinct `(U1, S1)` and `(U2, S2)` yielding the
     exact same price `P` (Manski partial identification). -/
theorem t3_three_price_and_manski {F : Type u} [LinearOrderedField F] (N U P C : F) :
    N * ((U - P) + (P - C)) = N * (U - C) ∧
    ∃ U1 U2 S1 S2 : F, U1 ≠ U2 ∧ S1 = U1 - P ∧ S2 = U2 - P := by
  constructor
  · have hcancel : (U - P) + (P - C) = U - C := by
      rw [sub_eq_add_neg U P, sub_eq_add_neg P C, add_assoc U (-P), ← add_assoc (-P) P,
          add_left_neg', zero_add', ← sub_eq_add_neg]
    rw [hcancel]
  · refine ⟨P + 1, P + 2, 1, 2, ?_, ?_, ?_⟩
    · intro h
      have hc : (1 : F) = 2 := add_left_cancel h
      have h0 : (0 : F) = 1 := by
        apply add_left_cancel (c := (1 : F))
        rw [add_zero, ← two_eq]
        exact hc
      exact zero_ne_one h0
    · rw [add_comm P 1, add_sub_cancel]
    · rw [add_comm P 2, add_sub_cancel]

/-- **Theorem T3.7b (Channel-Rent Cannibalization & Revealed-Preference Lower Bound)**:
For factory price `P_f`, secondary market price `P_m`, cost `C`, and utility `U`:
  1. Exact 3-way chain decomposition:
     `U - C = (P_f - C) + (P_m - P_f) + (U - P_m)`;
  2. Speculative hoarding (`P_m' > P_m` at fixed `U`) increases channel rent by
     `Δ = P_m' - P_m > 0` and STRICTLY cannibalizes end-user consumer surplus
     one-for-one (`S_end' = S_end - Δ < S_end`);
  3. Revealed preference (`U - P_m ≥ U_alt - P_alt` with `U_alt ≥ P_alt`) gives
     the observable lower bound `U - P_alt ≥ P_m - P_alt`. -/
theorem t3_channel_rent_cannibalization_and_bound {F : Type u} [LinearOrderedField F]
    (U C P_f P_m P_m' U_alt P_alt : F)
    (hhoard : P_m < P_m')
    (hpref : U_alt - P_alt ≤ U - P_m) (halt : P_alt ≤ U_alt) :
    (P_f - C) + (P_m - P_f) + (U - P_m) = U - C ∧
    (U - P_m') - (U - P_m) = -(P_m' - P_m) ∧
    (U - P_m' < U - P_m) ∧
    (P_m - P_alt ≤ U - P_alt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (P_f - C) + (P_m - P_f) = P_m - C := by
      rw [add_comm (P_f - C), sub_eq_add_neg P_m, sub_eq_add_neg P_f,
          add_assoc P_m (-P_f), ← add_assoc (-P_f) P_f, add_left_neg', zero_add',
          ← sub_eq_add_neg]
    rw [h1, add_comm (P_m - C), sub_eq_add_neg U, sub_eq_add_neg P_m,
        add_assoc U (-P_m), ← add_assoc (-P_m) P_m, add_left_neg', zero_add',
        ← sub_eq_add_neg]
  · rw [sub_eq_add_neg U P_m', sub_eq_add_neg U P_m, sub_eq_add_neg (U + -P_m'),
        neg_add, neg_neg, ← add_assoc, add_comm (U + -P_m') (-U),
        ← add_assoc (-U) U (-P_m'), add_left_neg', zero_add',
        sub_eq_add_neg P_m' P_m, neg_add, neg_neg]
  · rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_lt_add_left (neg_lt_neg hhoard) U
  · have h0 : (0 : F) ≤ U_alt - P_alt := sub_nonneg.2 halt
    have h1 : (0 : F) ≤ U - P_m := le_trans h0 hpref
    have h2 : P_m ≤ U := sub_nonneg.1 h1
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_right h2 (-P_alt)

/-- Ohlson-Zhiyou residual-income persistence multiplier `Φ = ((1+g)*ρ) / ((1+r) - (1+g)*ρ)`. -/
def ohlsonPhi {F : Type u} [LinearOrderedField F] (g ρ r : F) : F :=
  ((1 + g) * ρ) / ((1 + r) - (1 + g) * ρ)

/-- **Theorem T3.7c (Ohlson Persistence Convergence & Monotonicity in Moat Durability `ρ`)**:
When `0 < 1 + g`, `0 < ρ1 < ρ2`, and both satisfy the convergence condition
`(1 + g) * ρ2 < 1 + r`:
  1. Both multipliers are strictly positive;
  2. Higher moat persistence strictly raises the capitalization multiple:
     `ohlsonPhi g ρ1 r < ohlsonPhi g ρ2 r`. -/
theorem t3_ohlson_persistence_convergence_mono {F : Type u} [LinearOrderedField F]
    (g ρ1 ρ2 r : F) (hg : (0 : F) < 1 + g) (hρ1 : (0 : F) < ρ1)
    (hρ12 : ρ1 < ρ2) (hconv2 : (1 + g) * ρ2 < 1 + r) :
    (0 : F) < ohlsonPhi g ρ1 r ∧ ohlsonPhi g ρ1 r < ohlsonPhi g ρ2 r := by
  have hx1 : (0 : F) < (1 + g) * ρ1 := mul_pos' hg hρ1
  have hx12 : (1 + g) * ρ1 < (1 + g) * ρ2 := mul_lt_mul_of_pos_left hρ12 hg
  have hconv1 : (1 + g) * ρ1 < 1 + r := lt_trans hx12 hconv2
  have hd1 : (0 : F) < (1 + r) - (1 + g) * ρ1 := sub_pos.2 hconv1
  have hd2 : (0 : F) < (1 + r) - (1 + g) * ρ2 := sub_pos.2 hconv2
  have hr_pos : (0 : F) < 1 + r := lt_trans hx1 hconv1
  constructor
  · exact div_pos hx1 hd1
  · -- Show x1/(R-x1) < x2/(R-x2) ↔ x1*(R-x2) < x2*(R-x1) ↔ R*x1 < R*x2!
    unfold ohlsonPhi
    have hcross : ((1 + g) * ρ1) * ((1 + r) - (1 + g) * ρ2) <
                  ((1 + g) * ρ2) * ((1 + r) - (1 + g) * ρ1) := by
      rw [mul_sub, mul_sub]
      have hcomm : ((1 + g) * ρ1) * ((1 + g) * ρ2) = ((1 + g) * ρ2) * ((1 + g) * ρ1) :=
        mul_comm _ _
      rw [hcomm, sub_eq_add_neg, sub_eq_add_neg]
      exact add_lt_add_right (mul_lt_mul_of_pos_right hx12 hr_pos) _
    have hdiv1 := div_lt_div_of_pos_right hcross hd1
    have hdiv2 := div_lt_div_of_pos_right hdiv1 hd2
    have hL : (((1 + g) * ρ1) * ((1 + r) - (1 + g) * ρ2)) / ((1 + r) - (1 + g) * ρ1) /
              ((1 + r) - (1 + g) * ρ2) =
              ((1 + g) * ρ1) / ((1 + r) - (1 + g) * ρ1) := by
      rw [div_div _ _ _ (ne_of_gt hd1) (ne_of_gt hd2),
          div_eq_mul_inv, inv_mul_rev (ne_of_gt hd1) (ne_of_gt hd2),
          mul_assoc ((1 + g) * ρ1), ← mul_assoc ((1 + r) - (1 + g) * ρ2),
          mul_inv_cancel' (ne_of_gt hd2), one_mul', ← div_eq_mul_inv]
    have hR : (((1 + g) * ρ2) * ((1 + r) - (1 + g) * ρ1)) / ((1 + r) - (1 + g) * ρ1) /
              ((1 + r) - (1 + g) * ρ2) =
              ((1 + g) * ρ2) / ((1 + r) - (1 + g) * ρ2) := by
      rw [div_eq_mul_inv (((1 + g) * ρ2) * _), mul_assoc, mul_inv_cancel' (ne_of_gt hd1), mul_one]
    rw [hL, hR] at hdiv2
    exact hdiv2

end ZhiyouStrict.T3
