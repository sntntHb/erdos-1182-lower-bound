# Erdős Problem #1182 — Unconditional World-Record Lower Bound $F(n) \ge \frac{13}{11}n - O(1) > \frac{139}{119}n > \frac{7}{6}n$

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/erdos-1182-lower-bound/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/erdos-1182-lower-bound/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733973.svg)](https://doi.org/10.5281/zenodo.24733973)

- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24733973](https://doi.org/10.5281/zenodo.24733973)
- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24733974](https://doi.org/10.5281/zenodo.24733974) ([Record 24733974](https://zenodo.org/records/24733974))

Formalized in **pure Lean 4 core (`v4.36.0`)** with **zero external imports**, **zero compiler warnings**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Main Theorems Verified in Lean (`Erdos1182LowerBound`)

Let $F(n)$ denote the largest integer $q \le \binom{n}{2}$ such that every connected $n$-vertex simple graph $G$ with $e(G) \le q$ edges is $3$-good ($R(K_3, G) = 2n - 1$).

1. **Threshold `3`-goodness (`erdos_1182_three_good` / `simple_three_good_of_11e_le`)**:
   For every $n \ge 4$, every connected $n$-vertex simple graph `G` with
   $$11 \cdot e(G) \le 13 \cdot n - 1$$
   (equivalently $e(G) \le n + \lfloor (2n - 1) / 11 \rfloor$) embeds in $R^c$ for every triangle-free graph $R$ on $2n - 1$ vertices.
2. **Unconditional world-record lower bound on $F(n)$ (`erdos_1182_lower_bound`)**:
   For every $n \ge 4$,
   $$11 \cdot F(n) \ge 13 \cdot n - 11 \qquad\left(\text{and } F(n) \ge \left\lfloor \frac{13n - 1}{11} \right\rfloor \approx 1.181818 n\right).$$
3. **Improvement over the $\frac{7}{6}n$ threshold (`erdos_1182_beats_seven_sixths`)**:
   For every $n \ge 67$,
   $$6 \cdot F(n) > 7 \cdot n \qquad \left(\text{down from } n \ge 769 \text{ in v1.0.0}; \text{ improving on Kataria (2026) } \tfrac{7}{6}n \text{ and BEFRS (1980) } \tfrac{17}{15}n\right).$$
   At $n = 66$, $\lfloor (13 \cdot 66 - 1)/11 \rfloor = 77 = \frac{7}{6} \cdot 66$, whereas at $n = 67$, $\lfloor (13 \cdot 67 - 1)/11 \rfloor = 79$ and $6 \cdot 79 = 474 > 469 = 7 \cdot 67$.
4. **Strict improvement over v1.0.0 (`erdos_1182_beats_previous_record`)**:
   For every $n \ge 73$,
   $$119 \cdot F(n) > 139 \cdot n.$$

> **Scope & Open Status Note:** This repository proves the strict world-record lower bound $F(n) \ge \frac{13}{11}n - O(1) > \frac{139}{119}n > \frac{7}{6}n$ (pairing with the upper bound $F(n) < \frac{11}{2}n$ in [`sntntHb/erdos-1182-upper-bound`](https://github.com/sntntHb/erdos-1182-upper-bound)). Brandt's full lower-bound conjecture $2n < F(n)$ remains **open**.

## Elementary Sliding-Window Amplification Proof Architecture (v2.0.0)

The formal proof in [Erdos1182LowerBound.lean](Erdos1182LowerBound.lean) avoids Szemerédi regularity, flag algebras, and Sidorenko counting entirely:

1. **Foundations & Combinatorial Engines (Sections 1–2):** Exact finite `SimpleGraph`/`PropGraph` equivalence, `sortDesc`, `list_cauchy_schwarz`, constructive `hall_marriage` / `hall_deficiency`, König bipartite minimum-degree matching (`bipartite_matching_of_mindeg_edge_bound`), and sliding-window `k`-tuple averaging (`exists_kTuple_pair_sum_ge`).
2. **Elementary Non-Subdivided Spine Bound (Section 3):** Self-contained 2-step proof of `ramsey_K3_le_v_add_two_e`: $R(K_3, F) \le |V(F)| + 2 e(F)$ for every simple graph $F$.
3. **Single-Host Core Reduction (Section 4):** Strips leaves (`delLast_lift`) and contracts adjacent degree-2 pairs (`contractLast_lift`, handling both triangles and distinct-neighbor degree-2 paths) inside a fixed $K_3$-free host $R$ with $\Delta(R) \le n - 2$ (`reduce_to_core`).
4. **Sliding-Window Core Embedding under $11k \le p$ (Sections 5–6, `core_embeds_of_p_ge_11k`):**
   - **Case 1 ($\alpha(R) \ge \ell$):** Direct embedding into a maximum independent set `I`.
   - **Case 2 ($2M \le p - \ell$):** Embeds the $V_3$ spine using `ramsey_K3_le_v_add_two_e` ($|V_3| + 2e_3 \le 8k \le p$), then extends greedily over degree-2 vertices $S_2$.
   - **Case 3 ($p - \ell < 2M$ and $M < \ell$):** Partitions $I = I_{\mathrm{free}} \sqcup I_{\mathrm{rem}}$ at `ℓ ≤ ufn x`:
     - **Subcase 3.1 (`t - 1 ≤ m_f`, `embed_core_subcase_3_1`):** Embeds $t - 1$ or $t$ vertices of $V_3$ into $I_{\mathrm{free}}$ and completes a greedy degree-$\ge r$ matching of $S_2$ into $W = V(R) \setminus I$.
     - **Subcase 3.2 (`m_f ≤ t - 2`, `j = t - m_f ≥ 2`):** Embeds top-$d_{S_2}$ vertices $H_{\mathrm{free}}$ into $I_{\mathrm{free}}$ and orders $I_{\mathrm{rem}}$ by `ufn` (`I_s`). Either `st ≥ r` lets $S_{\mathrm{free}}$ match directly into $W$, or else a contradiction from assuming all $j$-windows $I_s[a : a + j]$ fail König's matching threshold: Cauchy–Schwarz on each window forces exponential degree-2 amplification (`amp_deg2_of_9_5`, `window_exp_blowup`, `window_blowup_contradiction`) contradicting the window capacity bound `U_gap = ℓ - 1 - dm`, certified across both $3M \le p$ and $3M > p$ regimes (`case3_11k_bounds`) by 22 pure-`Nat` fast polynomial certificates (`polyA_*`, `polyB_*`, `poly_r1_*`).
5. **Main Reduction & Crossings (Section 7):** `simple_three_good_of_11e_le`, `erdos_1182_three_good`, `erdos_1182_lower_bound`, `erdos_1182_beats_seven_sixths`, and `erdos_1182_beats_previous_record`.

## Repository Contents

- `Erdos1182LowerBound.lean` — Complete pure Lean `v4.36.0` formalization (8,012 lines, 0 warnings, 266 audited declarations).
- `audit_lean.py` — Static forbidden-token scan (`sorry`/`admit`/`axiom`/`native_decide`/`partial`/`unsafe`/`import`), zero-warning `.olean` compilation, and nonce-signed `Lean.collectAxioms` check on all 11 v2.0.0 key theorems.
- `verify_all.py` — Independent pure-stdlib Python verification suite:
  - Suite 1: 441 constructive leaf-stripping and adjacent degree-2 contraction lifts across $K_3$-free hosts (`And(4)`, `And(6)`, $C_5$ blowups, and maximal $K_3$-free graphs).
  - Suite 2: Constructive core embeddings at $p \ge 11k$ exercising all 5 v2.0.0 branches (`Case1`, `Case2`, `Case3_1`, `Case3_2_free`, `Case3_2_win`) via Bron–Kerbosch + sliding-window Kuhn matching.
  - Suite 3: Exact integer verification of all 22 polynomial certificates, exhaustive `case3_11k_bounds` check for $k = 1 \dots 14$ (51,150 tuples), and exact threshold crossings $n \ge 67$ ($> \frac{7}{6}n$) and $n \ge 73$ ($> \frac{139}{119}n$).
- `.github/workflows/verify.yml` — Node 24 CI workflow (`actions/checkout@v7`, `actions/setup-python@v7`) running both the Lean audit and the Python test suite.
- `lean-toolchain` — Pinned to `leanprover/lean4:v4.36.0`.

## Reproduce Locally

```bash
# 1. Direct zero-warning Lean 4.36.0 check
elan run leanprover/lean4:v4.36.0 lean Erdos1182LowerBound.lean

# 2. Static scan + zero-warning build + nonce-signed axiom audit
python3 audit_lean.py

# 3. Independent pure-stdlib Python verification
python3 verify_all.py
```
