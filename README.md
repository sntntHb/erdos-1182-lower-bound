# Erdős Problem #1182 — Unconditional World-Record Lower Bound $F(n) \ge \frac{139}{119}n - O(1) > \frac{7}{6}n$

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/erdos-1182-lower-bound/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/erdos-1182-lower-bound/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24733974.svg)](https://doi.org/10.5281/zenodo.24733974)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24733974](https://doi.org/10.5281/zenodo.24733974) ([Record 24733974](https://zenodo.org/records/24733974))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24733973](https://doi.org/10.5281/zenodo.24733973)

Formalized in **pure Lean 4 core (`v4.36.0`)** with **zero external imports**, **zero compiler warnings**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Main Theorems Verified in Lean (`Erdos1182LowerBound`)

Let $F(n)$ denote the largest integer $q \le \binom{n}{2}$ such that every connected $n$-vertex simple graph $G$ with $e(G) \le q$ edges is $3$-good ($R(K_3, G) = 2n - 1$).

1. **Threshold `3`-goodness (`erdos_1182_three_good`)**:
   For every $n \ge 4$, every connected $n$-vertex simple graph `G : PropGraph n` with
   $$119 \cdot e(G) \le 139 \cdot n - 10$$
   (equivalently $e(G) \le n + \lfloor 10(2n - 1) / 119 \rfloor$) embeds in $R^c$ for every triangle-free graph $R$ on $2n - 1$ vertices.
2. **Unconditional lower bound on $F(n)$ (`erdos_1182_lower_bound`)**:
   For every $n \ge 4$,
   $$119 \cdot F(n) \ge 139 \cdot n - 128 \qquad\left(\text{and } F(n) \ge \left\lfloor \frac{139n - 10}{119} \right\rfloor \approx 1.168067 n\right).$$
3. **Strict improvement over the $\frac{7}{6}n$ world record (`erdos_1182_beats_seven_sixths`)**:
   For every $n \ge 769$,
   $$6 \cdot F(n) > 7 \cdot n \qquad \left(\text{improving on Kataria (2026) } \tfrac{7}{6}n \text{ and BEFRS (1980) } \tfrac{17}{15}n\right).$$
   Notice at the exact crossing point $n = 768$, $\lfloor (139 \cdot 768 - 10)/119 \rfloor = 896 = \frac{7}{6} \cdot 768$, whereas at $n = 769$, $\lfloor (139 \cdot 769 - 10)/119 \rfloor = 898$ and $6 \cdot 898 = 5388 > 5383 = 7 \cdot 769$.

> **Scope & Open Status Note:** This repository proves the strict world-record lower bound $F(n) \ge \frac{139}{119}n - O(1) > \frac{7}{6}n$ (pairing with the upper bound $F(n) < \frac{11}{2}n$ in [`sntntHb/erdos-1182-upper-bound`](https://github.com/sntntHb/erdos-1182-upper-bound)). Brandt's full lower-bound conjecture $2n < F(n)$ remains **open**.

## Elementary Zero-Sidorenko Proof Architecture

The formal proof in [Erdos1182LowerBound.lean](Erdos1182LowerBound.lean) avoids Szemerédi regularity, flag algebras, and Sidorenko counting entirely:

1. **Foundations & Combinatorial Engines (Sections 1–2):** Exact finite `SimpleGraph`/`PropGraph` equivalence, `sortDesc`, `list_cauchy_schwarz`, constructive `hall_marriage` / `hall_deficiency`, König bipartite degree-cap matching (`bipartite_matching_of_edge_bound`), and exact `k`-tuple averaging (`exists_kTuple_pair_sum_ge`).
2. **Elementary Non-Subdivided Spine Bound (Section 3):** Self-contained 2-step proof of `ramsey_K3_le_v_add_two_e`: $R(K_3, F) \le |V(F)| + 2 e(F)$ for every simple graph $F$ (map high-degree vertices into a max independent set $I(R)$ of size $M \ge 1$, then extend greedily over the remaining vertices using $\deg_R \le M$).
3. **Single-Host Core Reduction (Section 4):** Strips leaves (`delLast_lift`) and contracts adjacent degree-2 pairs (`contractLast_lift`, handling both triangles and distinct-neighbor degree-2 paths) inside a fixed $K_3$-free host $R$ with $\Delta(R) \le n - 2$ (`reduce_to_core`).
4. **Core Embedding under $10p \ge 119k$ (Sections 5–6, `core_embeds_of_10p_ge_119k`):**
   - **Case 1 ($\alpha(R) \ge \ell$):** Direct embedding into a maximum independent set `I`.
   - **Case 2 ($2M \le p - \ell$):** Embeds the $V_3$ spine using `ramsey_K3_le_v_add_two_e` ($|V_3| + 2e_3 \le 8k \le p$), then extends greedily over degree-2 vertices $S_2$.
   - **Case 3 ($g < M < \ell$, $g = \lfloor (p - \ell)/2 \rfloor$):** Splits into three constructive matching subcases (`3a`, `3b`, and `3c`), where the tight intermediate regime **Subcase 3c** maps $t_0 = t - M_1$ degree-3 vertices to low-degree vertices $I_{\mathrm{low}} \subseteq I$, places $H_1$ into $I_{\mathrm{high}}$ via $k$-tuple averaging + Cauchy–Schwarz on $W = V(R) \setminus I$, and applies `bipartite_matching_of_edge_bound` certified by five exact pure-`Nat` positive-residual polynomials (`poly_S0_gt_w`, `poly_A_I`, `poly_P_I`, `poly_A_II`, `poly_P_II`).
5. **Main Reduction & Crossing (Section 7):** `simple_three_good_of_119e_le`, `erdos_1182_three_good`, `erdos_1182_lower_bound`, and `erdos_1182_beats_seven_sixths`.

## Repository Contents

- `Erdos1182LowerBound.lean` — Complete pure Lean `v4.36.0` formalization (5,586 lines, 0 warnings).
- `audit_lean.py` — Static forbidden-token scan (`sorry`/`admit`/`axiom`/`native_decide`/`partial`/`unsafe`/`import`), zero-warning `.olean` compilation, and nonce-signed `Lean.collectAxioms` check on all key theorems.
- `verify_all.py` — Independent pure-stdlib Python verification suite:
  - Suite 1: 441 constructive leaf-stripping and adjacent degree-2 contraction lifts across $K_3$-free hosts (`And(4)`, `And(6)`, $C_5$ blowups, and maximal $K_3$-free graphs).
  - Suite 2: Constructive core embeddings exercising all five proof branches (`Case1`, `Case2`, `Case3a`, `Case3b`, `Case3c`) via Bron–Kerbosch + Kuhn matching.
  - Suite 3: Exact integer verification of the 5 polynomial certificates, exhaustive Subcase 3c inequality check for $k = 1 \dots 50$, and threshold verification for $n = 768 \dots 1999$.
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
