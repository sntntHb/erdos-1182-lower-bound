# Erdős Problem #1182 — Unconditional World-Record Lower Bound $43 F(n) \ge 51n - 46$ ($F(n) \ge \frac{51}{43}n - O(1) > \frac{639}{539}n > \frac{32}{27}n > \frac{13}{11}n > \frac{7}{6}n$)

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/erdos-1182-lower-bound/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/erdos-1182-lower-bound/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733973.svg)](https://doi.org/10.5281/zenodo.24733973)

- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24733973](https://doi.org/10.5281/zenodo.24733973)
- **Zenodo Archive (v3.0.0):** [https://doi.org/10.5281/zenodo.24808740](https://doi.org/10.5281/zenodo.24808740) ([Record 24808740](https://zenodo.org/records/24808740))
- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24733974](https://doi.org/10.5281/zenodo.24733974) ([Record 24733974](https://zenodo.org/records/24733974))

Formalized in **pure Lean 4 core (`v4.36.0`)** with **zero external imports**, **zero compiler warnings**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Main Theorems Verified in Lean (`Erdos1182LowerBound`)

Let $F(n)$ denote the largest integer $q \le \binom{n}{2}$ such that every connected $n$-vertex simple graph $G$ with $e(G) \le q$ edges is $3$-good ($R(K_3, G) = 2n - 1$).

1. **Threshold `3`-goodness (`erdos_1182_three_good` / `simple_three_good_of_43e_le`)**:
   For every $n \ge 4$, every connected $n$-vertex simple graph `G` with
   $$43 \cdot e(G) \le 51 \cdot n - 4$$
   (equivalently $e(G) \le n + \lfloor 4(2n - 1) / 43 \rfloor$) embeds in $R^c$ for every triangle-free graph $R$ on $2n - 1$ vertices.
2. **Unconditional world-record lower bound on $F(n)$ (`erdos_1182_lower_bound`)**:
   For every $n \ge 4$,
   $$43 \cdot F(n) \ge 51 \cdot n - 46 \qquad\left(\text{and } F(n) \ge \left\lfloor \frac{51n - 4}{43} \right\rfloor \approx 1.186047 n\right).$$
3. **Improvement over the $\frac{7}{6}n$ threshold (`erdos_1182_beats_seven_sixths`)**:
   For every $n \ge 56$,
   $$6 \cdot F(n) > 7 \cdot n \qquad \left(\text{down from } n \ge 67 \text{ in v2.0.0 and } n \ge 769 \text{ in v1.0.0}\right).$$
4. **Strict improvements over prior lower-bound records**:
   - **Beats v2.0.0 (`erdos_1182_beats_v2_record`)**: $11 \cdot F(n) > 13 \cdot n$ for all $n \ge 254$.
   - **Beats internal V3 (`erdos_1182_beats_v3_record`)**: $27 \cdot F(n) > 32 \cdot n$ for all $n \ge 1243$.
   - **Beats internal V4 (`erdos_1182_beats_v4_record`, `erdos_1182_beats_v4_at_22`)**: $539 \cdot F(n) > 639 \cdot n$ for all $n \ge 2067$, and $F(22) \ge 26 > 25$.

> **Scope & Open Status Note:** This repository proves the strict unconditional world-record lower bound $43 F(n) \ge 51n - 46$ ($F(n) \ge \frac{51}{43}n - O(1)$, pairing with the upper bound $F(n) < \frac{11}{2}n$ in [`sntntHb/erdos-1182-upper-bound`](https://github.com/sntntHb/erdos-1182-upper-bound)). Brandt's full lower-bound conjecture $2n < F(n)$ remains **open**.

## Proof Architecture (v3.0.0, `c = 43/4 = 10.75`)

The formal proof in [Erdos1182LowerBound.lean](Erdos1182LowerBound.lean) avoids Szemerédi regularity, flag algebras, and Sidorenko counting entirely:

1. **Foundations & Combinatorial Engines (Sections 1–2):** Exact finite `SimpleGraph`/`PropGraph` equivalence, `sortDesc`, `list_cauchy_schwarz`, constructive `hall_marriage` / `hall_deficiency`, König bipartite minimum-degree matching (`bipartite_matching_of_mindeg_edge_bound`), and sliding-window `k`-tuple averaging (`exists_kTuple_pair_sum_ge`).
2. **Elementary Non-Subdivided Spine Bound (Section 3):** Self-contained 2-step proof of `ramsey_K3_le_v_add_two_e`: $R(K_3, F) \le |V(F)| + 2 e(F)$ for every simple graph $F$.
3. **Single-Host Core Reduction (Section 4):** Strips leaves (`delLast_lift`) and contracts adjacent degree-2 pairs (`contractLast_lift`, handling both triangles and distinct-neighbor degree-2 paths) inside a fixed $K_3$-free host $R$ with $\Delta(R) \le n - 2$ (`reduce_to_core`).
4. **Degree-Capped Prefix-Spread König + `17`-Scale Abel `A_+` Amplification under $43k \le 4p$ (Sections 5–6, `core_embeds_of_43k_le_4p`):**
   - **Case 1 ($\alpha(R) \ge \ell$):** Direct embedding into a maximum independent set `I`.
   - **Case 2 ($2M \le p - \ell$):** Embeds the $V_3$ spine using `ramsey_K3_le_v_add_two_e`, then extends greedily over degree-2 vertices $S_2$.
   - **Case 3 ($p - \ell < 2M$ and $M < \ell$):** Uses core-size tightening `ℓ ≤ 5k - 2*Δ_t - e_3` + prefix-spread degree-capped König averaging (`I_s` ordered by `ufn`) across Regime A (`3M ≤ p`) and Regime B (`3M > p`, matching-split parity `ε ∈ {0, 1}`), deriving a contradiction from the discrete Abel `A_+` Gronwall window bound certified by `17`-scale `FastPoly` nonnegativity cones (`RegA` + `RegB` certificate environments, verified with zero negative coefficients).
5. **Main Reduction & Crossings (Section 7):** `simple_three_good_of_43e_le`, `erdos_1182_three_good`, `erdos_1182_lower_bound`, `erdos_1182_beats_v4_at_22`, `erdos_1182_beats_v4_record`, `erdos_1182_beats_v3_record`, `erdos_1182_beats_v2_record`, and `erdos_1182_beats_seven_sixths`.

## Repository Contents

- `Erdos1182LowerBound.lean` — Complete pure Lean `v4.36.0` formalization (17,500 lines, 0 warnings, 261 audited declarations).
- `audit_lean.py` — Static forbidden-token scan (`sorry`/`admit`/`axiom`/`native_decide`/`partial`/`unsafe`/`import`), zero-warning `.olean` compilation, and nonce-signed `Lean.collectAxioms` check on all 12 v3.0.0 key theorems.
- `verify_all.py` — Independent pure-stdlib Python verification suite:
  - Suite 1: Constructive leaf-stripping and adjacent degree-2 contraction lifts across $K_3$-free hosts (`And(4)`, `And(6)`, $C_5$ blowups, and maximal $K_3$-free graphs).
  - Suite 2: Constructive core embeddings exercising all 5 structural branches (`Case1`, `Case2`, `Case3_1`, `Case3_2_free`, `Case3_2_win`) via Bron–Kerbosch + sliding-window Kuhn matching.
  - Suite 3: Exact Abel `A_+` Nat unit tests (`16,800` cases), exhaustive discrete Nat check for `k = 1..20` (`381,500` tuples), exact `17`-scale `FastPoly` cone certificates (`RegA=27`, `RegB=73`), and exact threshold crossings (`F(22) ≥ 26`, `n ≥ 56`, `n ≥ 254`, `n ≥ 1243`, `n ≥ 2067`).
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
