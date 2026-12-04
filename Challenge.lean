module

/-!
# Erdős Problem #1182 — Unconditional Lower Bound $F(n) \ge \frac{13}{11} n - O(1)$

This module states the headline theorems proved in `Erdos1182LowerBound`:
- `erdos_1182_three_good`: every connected `n`-vertex simple graph (`n ≥ 4`) with
  `11 * e(G) ≤ 13 * n - 1` is `3`-good, i.e., embeds in the complement of every
  triangle-free graph on `2 * n - 1` vertices.
- `erdos_1182_lower_bound`: `11 * F n ≥ 13 * n - 11` for all `n ≥ 4`.
- `erdos_1182_beats_seven_sixths`: `6 * F n > 7 * n` for all `n ≥ 67`, strictly
  improving on the `(7/6) n` bound.

Brandt's full lower-bound conjecture `2 * n < F n` remains open and is not claimed here.
-/

@[expose] public section

namespace Erdos1182LowerBound

/-- Decidable finite simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  /-- Symmetric adjacency indicator. -/
  adj : Fin n → Fin n → Bool
  /-- Adjacency is symmetric. -/
  symm : ∀ u v, adj u v = adj v u
  /-- No self-loops. -/
  loopless : ∀ u, adj u u = false

/-- Mathematical `Prop`-valued simple graph on `Fin n`. -/
structure PropGraph (n : Nat) where
  /-- Symmetric adjacency relation. -/
  adj : Fin n → Fin n → Prop
  /-- Adjacency is symmetric. -/
  symm : ∀ u v, adj u v → adj v u
  /-- No self-loops. -/
  loopless : ∀ u, ¬ adj u u

/-- Noncomputable Boolean reflection of an arbitrary `PropGraph n` via classical choice. -/
noncomputable def PropGraph.toSimpleGraph {n : Nat} (G : PropGraph n) : SimpleGraph n :=
  letI := Classical.propDecidable
  { adj := fun u v => decide (G.adj u v)
    symm := by
      intro u v
      by_cases h : G.adj u v
      · have h2 : G.adj v u := G.symm u v h
        simp [h, h2]
      · have h2 : ¬ G.adj v u := fun hv => h (G.symm v u hv)
        simp [h, h2]
    loopless := by
      intro u
      simp [G.loopless u] }

/-- Number of undirected edges `{u, v}` with `u.val < v.val` in a `SimpleGraph n`. -/
def SimpleGraph.edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  ((List.finRange n).map fun u =>
    ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length).sum

/-- Reachability by a finite path in `PropGraph n`. -/
inductive PropReachable {n : Nat} (G : PropGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : PropReachable G u u
  | step {u v w : Fin n} : PropReachable G u v → G.adj v w → PropReachable G u w

/-- A `PropGraph n` is connected when `n > 0` and every pair of vertices is reachable. -/
def PropGraph.IsConnected {n : Nat} (G : PropGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, PropReachable G u v

/-- A `PropGraph p` is triangle-free when it contains no three mutually adjacent vertices. -/
def PropGraph.IsTriangleFree {p : Nat} (R : PropGraph p) : Prop :=
  ∀ a b c : Fin p, R.adj a b → R.adj b c → ¬ R.adj a c

/-- `G` embeds in the complement of `R` via an injective vertex map preserving non-adjacency. -/
def PropGraph.EmbedsInCompl {m p : Nat} (G : PropGraph m) (R : PropGraph p) : Prop :=
  ∃ f : Fin m → Fin p, Function.Injective f ∧
    ∀ u v : Fin m, G.adj u v → ¬ R.adj (f u) (f v)

/-- Number of undirected edges in a `PropGraph n`. -/
noncomputable def PropGraph.edgeCount {n : Nat} (G : PropGraph n) : Nat :=
  G.toSimpleGraph.edgeCount

/-- `G` is `3`-good when `G` embeds in the complement of every triangle-free graph on `2n - 1` vertices (so `R(K_3, G) = 2n - 1`). -/
def PropGraph.IsThreeGood {n : Nat} (G : PropGraph n) : Prop :=
  ∀ R : PropGraph (2 * n - 1), R.IsTriangleFree → G.EmbedsInCompl R

/-- Exact `Erdos1182.F n`: largest `q ≤ n * (n - 1) / 2` such that every connected `n`-vertex simple graph with at most `q` edges is `3`-good. -/
noncomputable def F (n : Nat) : Nat :=
  ((List.range (n * (n - 1) / 2 + 1)).filter fun q =>
    letI := Classical.propDecidable
    decide (∀ G : PropGraph n, G.IsConnected → G.edgeCount ≤ q → G.IsThreeGood)).foldl max 0

/-- Every connected `n`-vertex simple graph (`n ≥ 4`) with `11 * e(G) ≤ 13 * n - 1` is `3`-good. -/
theorem erdos_1182_three_good {n : Nat} (hn : 4 ≤ n) (G : PropGraph n)
    (hGc : G.IsConnected) (hGe : 11 * G.edgeCount ≤ 13 * n - 1) :
    G.IsThreeGood := by
  sorry

/-- Unconditional lower bound: `11 * F n ≥ 13 * n - 11` for all `n ≥ 4`. -/
theorem erdos_1182_lower_bound (n : Nat) (hn : 4 ≤ n) :
    11 * F n ≥ 13 * n - 11 := by
  sorry

/-- For all `n ≥ 67`, `6 * F n > 7 * n`, strictly improving on the `(7/6) n` bound. -/
theorem erdos_1182_beats_seven_sixths (n : Nat) (hn : 67 ≤ n) :
    6 * F n > 7 * n := by
  sorry

end Erdos1182LowerBound

end
