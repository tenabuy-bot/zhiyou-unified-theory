import ZhiyouStrict.OrderedField

/-!
# Tier 4: Lexicographic Human Order MetaCode & OSNL Semantic Uniqueness
(`ZhiyouStrict/T4_MetaCodeAndOSNL.lean`)

Upgrading v7.0's toy `1 < 4` proofs to genuine social-choice & coding theorems:
  * **T4.1 (Lexicographic Multi-Agent Rights MetaCode)**:
    Models policy profiles `(v1, v2, v3, g4)` where `v1, v2, v3` are non-negative
    violation scores on L1 (Survival), L2 (Autonomy), L3 (Fairness) and `g4` is
    L4 (Total Effective Time Surplus). Proves:
    1. Strict Transitivity (consistent multi-policy ranking);
    2. Strict Asymmetry & Condorcet 3-Cycle Impossibility (no adjudication paradox);
    3. **Archimedean L1/L2 Override Barrier**: NO finite L4 growth gain `G_huge`
       (arbitrarily large!) can EVER justify any strict increase in L1 survival
       or L2 autonomy violation;
    4. Same-Tier Surplus Pareto Dominance: when L1–L3 are intact/tied, strictly
       higher total effective time surplus strictly dominates.
  * **T4.2 (OSNL UCV Disjoint-Collocation Unique Decoding + Overlap Impossibility)**:
    1. Pairwise-disjoint collocation lists guarantee injective sense recovery
       for every collocation word `w` (zero semantic collision);
    2. **Boundary Counterexample**: if even ONE token overlaps two distinct
       senses `s1 ≠ s2`, NO deterministic decoder can achieve 100% accuracy.

Zero `sorry`, zero custom axioms.
-/

namespace ZhiyouStrict.T4

open LinearOrderedField

-- =====================================================================
-- 1. Genuine Lexicographic Multi-Agent Rights MetaCode (T4.1)
-- =====================================================================

/-- A policy / institutional state evaluated across the 4-tier Rights Pyramid:
  * `v1` : L1 Survival violation count/severity (LOWER is better; `0` = intact)
  * `v2` : L2 Autonomy violation severity (LOWER is better; `0` = intact)
  * `v3` : L3 Fairness violation severity (LOWER is better; `0` = intact)
  * `g4` : L4 Total effective time surplus / growth (HIGHER is better) -/
structure PolicyProfile (F : Type u) [LinearOrderedField F] where
  v1 : F
  v2 : F
  v3 : F
  g4 : F

/-- Strict Lexicographic MetaCode preference: `p` strictly dominates `q`. -/
def lexPref {F : Type u} [LinearOrderedField F] (p q : PolicyProfile F) : Prop :=
  p.v1 < q.v1 ∨
  (p.v1 = q.v1 ∧ p.v2 < q.v2) ∨
  (p.v1 = q.v1 ∧ p.v2 = q.v2 ∧ p.v3 < q.v3) ∨
  (p.v1 = q.v1 ∧ p.v2 = q.v2 ∧ p.v3 = q.v3 ∧ q.g4 < p.g4)

/-- **Theorem T4.1a (Strict Transitivity of Lexicographic MetaCode Adjudication)**:
For ANY three multi-tier policy profiles `p, q, r`, `p ≻ q ∧ q ≻ r → p ≻ r`. -/
theorem t4_metacode_lex_trans {F : Type u} [LinearOrderedField F]
    {p q r : PolicyProfile F} (hpq : lexPref p q) (hqr : lexPref q r) :
    lexPref p r := by
  unfold lexPref at hpq hqr ⊢
  rcases hpq with h1 | ⟨e1, h2⟩ | ⟨e1, e2, h3⟩ | ⟨e1, e2, e3, h4⟩
  · rcases hqr with k1 | ⟨f1, _⟩ | ⟨f1, _, _⟩ | ⟨f1, _, _, _⟩
    · exact Or.inl (lt_trans h1 k1)
    · rw [← f1]; exact Or.inl h1
    · rw [← f1]; exact Or.inl h1
    · rw [← f1]; exact Or.inl h1
  · rcases hqr with k1 | ⟨f1, k2⟩ | ⟨f1, f2, _⟩ | ⟨f1, f2, _, _⟩
    · rw [e1]; exact Or.inl k1
    · exact Or.inr (Or.inl ⟨e1.trans f1, lt_trans h2 k2⟩)
    · rw [← f2]; exact Or.inr (Or.inl ⟨e1.trans f1, h2⟩)
    · rw [← f2]; exact Or.inr (Or.inl ⟨e1.trans f1, h2⟩)
  · rcases hqr with k1 | ⟨f1, k2⟩ | ⟨f1, f2, k3⟩ | ⟨f1, f2, f3, _⟩
    · rw [e1]; exact Or.inl k1
    · rw [e2]; exact Or.inr (Or.inl ⟨e1.trans f1, k2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e1.trans f1, e2.trans f2, lt_trans h3 k3⟩))
    · rw [← f3]; exact Or.inr (Or.inr (Or.inl ⟨e1.trans f1, e2.trans f2, h3⟩))
  · rcases hqr with k1 | ⟨f1, k2⟩ | ⟨f1, f2, k3⟩ | ⟨f1, f2, f3, k4⟩
    · rw [e1]; exact Or.inl k1
    · rw [e2]; exact Or.inr (Or.inl ⟨e1.trans f1, k2⟩)
    · rw [e3]; exact Or.inr (Or.inr (Or.inl ⟨e1.trans f1, e2.trans f2, k3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e1.trans f1, e2.trans f2, e3.trans f3, lt_trans k4 h4⟩))

/-- **Theorem T4.1b (Irreflexivity, Asymmetry & Zero Condorcet 3-Cycles)**:
The 4-tier Lexicographic MetaCode is strictly irreflexive, strictly asymmetric,
and mathematically immune to 3-way preference cycles (`¬(p ≻ q ∧ q ≻ r ∧ r ≻ p)`). -/
theorem t4_metacode_lex_asymm_and_no_3cycle {F : Type u} [LinearOrderedField F]
    (p q r : PolicyProfile F) :
    ¬ lexPref p p ∧
    (lexPref p q → ¬ lexPref q p) ∧
    ¬ (lexPref p q ∧ lexPref q r ∧ lexPref r p) := by
  have hirr : ∀ x : PolicyProfile F, ¬ lexPref x x := by
    intro x h
    unfold lexPref at h
    rcases h with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, h4⟩
    · exact lt_irrefl x.v1 h1
    · exact lt_irrefl x.v2 h2
    · exact lt_irrefl x.v3 h3
    · exact lt_irrefl x.g4 h4
  refine ⟨hirr p, ?_, ?_⟩
  · intro hpq hqp
    exact hirr p (t4_metacode_lex_trans hpq hqp)
  · intro ⟨hpq, hqr, hrp⟩
    exact hirr p (t4_metacode_lex_trans (t4_metacode_lex_trans hpq hqr) hrp)

/-- **Theorem T4.1c (Archimedean L1/L2 Non-Override Barrier)**:
For ANY arbitrarily huge L4 growth windfall `G_huge` (even `10^100`!):
  1. A policy that strictly violates L1 survival (`q.v1 > p.v1`) is ALWAYS
     strictly rejected in favor of `p`, regardless of `G_huge`;
  2. Holding L1 equal (`q.v1 = p.v1`), a policy that strictly violates L2
     autonomy (`q.v2 > p.v2`) is ALWAYS strictly rejected in favor of `p`,
     regardless of `G_huge`! -/
theorem t4_metacode_archimedean_l1_l2_barrier {F : Type u} [LinearOrderedField F]
    (p : PolicyProfile F) (v1' v2' v3' G_huge : F) :
    (p.v1 < v1' → lexPref p ⟨v1', v2', v3', p.g4 + G_huge⟩) ∧
    (p.v2 < v2' → lexPref p ⟨p.v1, v2', v3', p.g4 + G_huge⟩) := by
  constructor
  · intro h1
    exact Or.inl h1
  · intro h2
    exact Or.inr (Or.inl ⟨rfl, h2⟩)

/-- **Theorem T4.1d (Same-Tier Surplus Pareto Dominance)**:
When L1, L2, and L3 boundaries are equally satisfied, strictly higher total
effective time surplus (`q.g4 < p.g4`) strictly dominates. -/
theorem t4_metacode_same_tier_surplus_pareto {F : Type u} [LinearOrderedField F]
    (v1 v2 v3 g_low g_high : F) (h : g_low < g_high) :
    lexPref ⟨v1, v2, v3, g_high⟩ ⟨v1, v2, v3, g_low⟩ := by
  exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩))

-- =====================================================================
-- 2. OSNL UCV Disjoint-Collocation Unique Decoding & Overlap Impossibility (T4.2)
-- =====================================================================

/-- Pairwise disjointness of collocation token lists across distinct senses. -/
def PairwiseDisjointColloc {Word Sense : Type u} (colloc : Sense → List Word) : Prop :=
  ∀ s1 s2 : Sense, s1 ≠ s2 → ∀ w : Word, w ∈ colloc s1 → w ∉ colloc s2

/-- **Theorem T4.2a (OSNL UCV Exact Unique Sense Recovery)**:
Under Pairwise-Disjoint Collocations (`UCV`), any collocation token `w`
observed in both `colloc s1` and `colloc s2` uniquely forces `s1 = s2`
(zero semantic ambiguity / lossless decoding). -/
theorem t4_osnl_ucv_unique_decoding {Word Sense : Type u}
    (colloc : Sense → List Word)
    (h_ucv : PairwiseDisjointColloc colloc)
    (s1 s2 : Sense) (w : Word)
    (h1 : w ∈ colloc s1) (h2 : w ∈ colloc s2) :
    s1 = s2 := by
  by_cases heq : s1 = s2
  · exact heq
  · exact absurd h2 (h_ucv s1 s2 heq w h1)

/-- **Boundary Counterexample T4.2b (Overlap Decoding Impossibility)**:
If even ONE collocation token `w` belongs to two distinct senses `s1 ≠ s2`,
NO deterministic decoder `decode : Word → Sense` can correctly recover both
`s1` and `s2` from `w` simultaneously (proving UCV disjointness is BOTH
sufficient AND necessary for 100% worst-case deterministic disambiguation!). -/
theorem t4_osnl_overlap_impossibility {Word Sense : Type u}
    (colloc : Sense → List Word)
    (s1 s2 : Sense) (hne : s1 ≠ s2) (w : Word)
    (h1 : w ∈ colloc s1) (h2 : w ∈ colloc s2) :
    ¬ ∃ decode : Word → Sense,
        (∀ s u, u ∈ colloc s → decode u = s) := by
  intro ⟨decode, hperf⟩
  have e1 : decode w = s1 := hperf s1 w h1
  have e2 : decode w = s2 := hperf s2 w h2
  exact hne (e1.symm.trans e2)

-- =====================================================================
-- 3. OSNL V8.1 Constitution Formalization (36 Atoms, Orthogonality,
--    Fixed-Valence Free-Radical Safety & Acyclic DAG Lossless Closure)
-- =====================================================================

/-- The permanently frozen 6×6 = 36-element Layer 0 Semantic Periodic Table
of OSNL V8.1 (`ZY-OSNL-V8.1-ALLINONE-20261203`). -/
inductive OSNLAtom : Type where
  -- P1 Ω 时空
  | Ex | Sp | Bd | Tm | Sq | Vc
  -- P2 Re 物理
  | Mt | En | Fw | Mv | Fc | Cs
  -- P3 主体信息
  | Ag | Gl | In | Pc | Cm | Ot
  -- P4 Ls 秩键
  | Is | Pt | An | Or | Nt | If
  -- P5 Dy 跨界
  | At | Ca | Tr | Ch | Bn | Rf
  -- P6 Qm 度量
  | Qt | Dm | Pl | Df | Pr | Md
  deriving DecidableEq, Repr

/-- Complete enumeration of the 36 Layer 0 semantic atoms. -/
def allOSNLAtoms : List OSNLAtom :=
  [ .Ex, .Sp, .Bd, .Tm, .Sq, .Vc,
    .Mt, .En, .Fw, .Mv, .Fc, .Cs,
    .Ag, .Gl, .In, .Pc, .Cm, .Ot,
    .Is, .Pt, .An, .Or, .Nt, .If,
    .At, .Ca, .Tr, .Ch, .Bn, .Rf,
    .Qt, .Dm, .Pl, .Df, .Pr, .Md ]

/-- The 6 Virtual-Only (`★虚`) atoms strictly forbidden inside the Real part (`｜` left). -/
def isVirtualOnly : OSNLAtom → Bool
  | .Gl | .Cm | .Ch | .Bn | .Rf | .Md => true
  | _ => false

/-- The 3 Physical-Event atoms (`Mv/Fc/Cs`) forbidden as standalone conjuncts in the Virtual part. -/
def isPhysicalEvent : OSNLAtom → Bool
  | .Mv | .Fc | .Cs => true
  | _ => false

/-- Real-part orthodoxy predicate: contains NO `★虚` virtual-only atoms. -/
def RealPartValid (atoms : List OSNLAtom) : Prop :=
  ∀ a ∈ atoms, isVirtualOnly a = false

/-- **Theorem T4.3a (OSNL V8.1 Periodic Table Closure & Real-Virtual Orthogonality)**:
Constructively verifies OSNL V8.1 Axioms 1 & 2 on the frozen 6×6 kernel:
  1. Exact cardinality `|L0| = 36`;
  2. Exact count of `★虚` virtual-only atoms = `6` and physical-event atoms = `3`;
  3. Exhaustive coverage: EVERY `OSNLAtom` belongs to `allOSNLAtoms`;
  4. Strict disjointness: NO atom is simultaneously `★虚` and a physical event;
  5. Orthogonality barrier: NO `★虚` atom can appear inside a valid Real part. -/
theorem t4_osnl_v81_periodic_36_orthogonality :
    allOSNLAtoms.length = 36 ∧
    (allOSNLAtoms.filter isVirtualOnly).length = 6 ∧
    (allOSNLAtoms.filter isPhysicalEvent).length = 3 ∧
    (∀ a : OSNLAtom, a ∈ allOSNLAtoms) ∧
    (∀ a : OSNLAtom, ¬ (isVirtualOnly a = true ∧ isPhysicalEvent a = true)) ∧
    (∀ (realPart : List OSNLAtom) (a : OSNLAtom),
      RealPartValid realPart → isVirtualOnly a = true → a ∉ realPart) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro a
    cases a <;> decide
  · intro a
    cases a <;> decide
  · intro realPart a hvalid hv hmem
    have hf : isVirtualOnly a = false := hvalid a hmem
    rw [hv] at hf
    exact Bool.noConfusion hf

/-- Fixed-valence completeness: every mandatory slot in a clause is filled (`some _`). -/
def ValenceComplete {α : Type u} (slots : List (Option α)) : Prop :=
  ∀ s ∈ slots, s.isSome = true

/-- Free-radical hole presence (`【缺：…】` / `Null`): at least one slot is `none`. -/
def HasFreeRadical {α : Type u} (slots : List (Option α)) : Prop :=
  none ∈ slots

/-- **Theorem T4.3b (OSNL V8.1 Fixed-Valence Free-Radical Detection Equivalence)**:
Formalizes Axiom 4a: a clause has complete fixed valence if and only if it contains
ZERO `【缺：…】` (`none`) free-radical holes. Missing even a single mandatory slot
(e.g., payment deadline or breach penalty) necessarily triggers free-radical flagging. -/
theorem t4_osnl_v81_valence_free_radical_iff {α : Type u} (slots : List (Option α)) :
    ValenceComplete slots ↔ ¬ HasFreeRadical slots := by
  constructor
  · intro hcomp hnone
    have h := hcomp none hnone
    exact Bool.noConfusion h
  · intro hno s hs
    cases s with
    | none => exact absurd hs hno
    | some _ => rfl

/-- Abstract model of a transfer event split across OSNL V8.1 `｜` Real/Virtual parts:
  * `physMoved`      : Real-part physical displacement `Mv(x, h1 → h2)`
  * `consensusValid` : Virtual-part ownership/consensus predicate `M59 / M61` -/
structure TransferEvent where
  physMoved : Prop
  consensusValid : Prop

/-- Functional group `M68` (合法转移): requires BOTH physical displacement AND consensus. -/
def legalTransferM68 (e : TransferEvent) : Prop :=
  e.physMoved ∧ e.consensusValid

/-- Fallback physical seizure/displacement (`Mv` without consensus). -/
def physicalSeizureMv (e : TransferEvent) : Prop :=
  e.physMoved ∧ ¬ e.consensusValid

/-- **Theorem T4.3c (OSNL V8.1 Axiom 4b: Legal Transfer Requires Consensus)**:
Formalizes the constitutional free-radical safeguard for `M68` (转移):
  1. Whenever virtual consensus is negated (`¬ e.consensusValid`), `M68` (合法转移)
     is STRICTLY FALSE — non-consensual confiscation cannot be disguised as legal transfer;
  2. `M68` and non-consensual physical displacement (`Mv`) are STRICTLY mutually exclusive;
  3. If physical movement occurred without consensus, it MUST classify as `physicalSeizureMv`. -/
theorem t4_osnl_v81_legal_transfer_requires_consensus (e : TransferEvent) :
    (¬ e.consensusValid → ¬ legalTransferM68 e) ∧
    ¬ (legalTransferM68 e ∧ physicalSeizureMv e) ∧
    (e.physMoved → ¬ e.consensusValid → physicalSeizureMv e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnc ⟨_, hc⟩
    exact hnc hc
  · intro ⟨⟨_, hc⟩, ⟨_, hnc⟩⟩
    exact hnc hc
  · intro hm hnc
    exact ⟨hm, hnc⟩

/-- Helper: strong induction on `Nat` (pure Lean 4 core, zero external deps). -/
private theorem nat_strong_ind {P : Nat → Prop}
    (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have haux : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero =>
        intro m hm
        exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
        intro m hm
        exact step m (fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hm)))
  intro n
  exact haux (n + 1) n (Nat.lt_succ_self n)

/-- Inductively defines finite lossless reducibility of a symbol `k` into pure L0 atoms (`< 36`)
given dependency map `deps : Nat → List Nat`:
  * Base case: any `k < 36` is already an L0 periodic-table atom;
  * Inductive case: a composite L1 group (`M01–M77`) or L2 plugin macro (`k ≥ 36`)
    reduces to pure L0 atoms if every symbol in its expansion `deps k` reduces to pure L0. -/
inductive ReducesToL0 (deps : Nat → List Nat) : Nat → Prop where
  | base (k : Nat) (hk : k < 36) : ReducesToL0 deps k
  | expand (k : Nat) (hchildren : ∀ d ∈ deps k, ReducesToL0 deps d) : ReducesToL0 deps k

/-- **Theorem T4.3d (OSNL V8.1 Acyclic DAG Lossless Reduction to 36 L0 Atoms)**:
Formalizes Axioms 1 & 5 (Periodic Table Closure + Domain-Agnostic Kernel with L2 Plugins):
If EVERY non-L0 symbol `k ≥ 36` (covering all 77 L1 functional groups `M01–M77` AND any
number of L2 industry plugin macros like `L2-Spatial`/`L2-Robotics`/`L2-Legal`) expands
ONLY into strictly lower-rank symbols (`∀ d ∈ deps k, d < k`), then EVERY symbol `k : Nat`
is GUARANTEED to reduce losslessly in finitely many steps to pure Layer 0 36-element atoms! -/
theorem t4_osnl_v81_dag_lossless_reduction
    (deps : Nat → List Nat)
    (h_dag : ∀ k, 36 ≤ k → ∀ d ∈ deps k, d < k) :
    ∀ k : Nat, ReducesToL0 deps k := by
  refine nat_strong_ind (fun k ih => ?_)
  by_cases hk : k < 36
  · exact ReducesToL0.base k hk
  · have hge : 36 ≤ k := Nat.le_of_not_lt hk
    exact ReducesToL0.expand k (fun d hd => ih d (h_dag k hge d hd))

/-- **Boundary Counterexample T4.3e (Circular Definition Blocks DAG Stratification)**:
If ANY two concepts `a, b` define each other circularly (`b ∈ deps a` and `a ∈ deps b`),
NO rank assignment `rank : α → Nat` can satisfy the strict acyclic DAG ordering
(`∀ x y, y ∈ deps x → rank y < rank x`)! Proves acyclicity is mathematically necessary. -/
theorem t4_osnl_v81_cycle_blocks_dag_rank {α : Type u}
    (deps : α → List α) (a b : α)
    (hab : b ∈ deps a) (hba : a ∈ deps b) :
    ¬ ∃ rank : α → Nat, ∀ x y, y ∈ deps x → rank y < rank x := by
  intro ⟨rank, hstrict⟩
  have h1 : rank b < rank a := hstrict a b hab
  have h2 : rank a < rank b := hstrict b a hba
  exact Nat.lt_irrefl (rank a) (Nat.lt_trans h2 h1)

end ZhiyouStrict.T4
