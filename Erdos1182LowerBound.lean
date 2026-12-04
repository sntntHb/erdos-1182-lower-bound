module

/-!
# Erdős Problem #1182 (v2.0.0): Unconditional World-Record Lower Bound `F(n) ≥ (13/11) n - O(1) > (7/6) n`

Formalized in pure Lean 4.36.0 core with zero external imports and only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We prove that for every `n ≥ 4`, every connected simple graph `G` on `n` vertices with
`11 * e(G) ≤ 13 * n - 1` (equivalently `e(G) ≤ n + ⌊(2n - 1) / 11⌋`) is `3`-good:
every triangle-free simple graph `R` on `2n - 1` vertices contains `G` in its complement `Rᶜ`.
In particular `11 * F(n) ≥ 13 * n - 11` for all `n ≥ 4`, `6 * F(n) > 7 * n` for all `n ≥ 67`,
and `119 * F(n) > 139 * n` for all `n ≥ 73` (strictly beating our v1.0.0 record).
Note: Brandt's conjectured full lower bound `2n < F(n)` remains OPEN.
-/

@[expose] public section

namespace Erdos1182LowerBound

/-! ## Section 1: Graph Foundations, Counting Helpers, and Problem Definition -/

/-- Decidable finite simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Mathematical `Prop`-valued simple graph on `Fin n` (quantifies over arbitrary relations). -/
structure PropGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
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

@[simp] theorem PropGraph.toSimpleGraph_adj_iff {n : Nat} (G : PropGraph n) (u v : Fin n) :
    G.toSimpleGraph.adj u v = true ↔ G.adj u v := by
  letI := Classical.propDecidable
  exact decide_eq_true_iff

/-- Degree of vertex `v` in `G`. -/
def SimpleGraph.deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Number of undirected edges `{u, v}` with `u.val < v.val`. -/
def SimpleGraph.edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  ((List.finRange n).map fun u =>
    ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length).sum

/-- Reachability by a path in `SimpleGraph n`. -/
inductive Reachable {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable G u u
  | step {u v w : Fin n} : Reachable G u v → G.adj v w = true → Reachable G u w

theorem Reachable.trans {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact Reachable.step ih he

theorem Reachable.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n} (h : Reachable G u v) :
    Reachable G v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step _ h2 ih =>
    exact Reachable.trans (Reachable.step (Reachable.refl _) (by rw [G.symm]; exact h2)) ih

/-- A graph is connected if it has at least one vertex and every pair is reachable. -/
def SimpleGraph.IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reachable G u v

def SimpleGraph.IsTriangleFree {p : Nat} (R : SimpleGraph p) : Prop :=
  ∀ a b c : Fin p, R.adj a b = true → R.adj b c = true → R.adj a c = false

def SimpleGraph.EmbedsInCompl {m p : Nat} (G : SimpleGraph m) (R : SimpleGraph p) : Prop :=
  ∃ f : Fin m → Fin p, Function.Injective f ∧
    ∀ u v : Fin m, G.adj u v = true → R.adj (f u) (f v) = false

/-- Mathematical definitions on `PropGraph`. -/
inductive PropReachable {n : Nat} (G : PropGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : PropReachable G u u
  | step {u v w : Fin n} : PropReachable G u v → G.adj v w → PropReachable G u w

def PropGraph.IsConnected {n : Nat} (G : PropGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, PropReachable G u v

def PropGraph.IsTriangleFree {p : Nat} (R : PropGraph p) : Prop :=
  ∀ a b c : Fin p, R.adj a b → R.adj b c → ¬ R.adj a c

def PropGraph.EmbedsInCompl {m p : Nat} (G : PropGraph m) (R : PropGraph p) : Prop :=
  ∃ f : Fin m → Fin p, Function.Injective f ∧
    ∀ u v : Fin m, G.adj u v → ¬ R.adj (f u) (f v)

noncomputable def PropGraph.edgeCount {n : Nat} (G : PropGraph n) : Nat :=
  G.toSimpleGraph.edgeCount

theorem propReachable_iff_reachable {n : Nat} (G : PropGraph n) (u v : Fin n) :
    PropReachable G u v ↔ Reachable G.toSimpleGraph u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Reachable.refl _
    | step _ he ih => exact Reachable.step ih ((PropGraph.toSimpleGraph_adj_iff G _ _).mpr he)
  · intro h
    induction h with
    | refl => exact PropReachable.refl _
    | step _ he ih => exact PropReachable.step ih ((PropGraph.toSimpleGraph_adj_iff G _ _).mp he)

theorem PropGraph.isConnected_iff {n : Nat} (G : PropGraph n) :
    G.IsConnected ↔ G.toSimpleGraph.IsConnected := by
  simp only [PropGraph.IsConnected, SimpleGraph.IsConnected, propReachable_iff_reachable]

theorem PropGraph.isTriangleFree_iff {p : Nat} (R : PropGraph p) :
    R.IsTriangleFree ↔ R.toSimpleGraph.IsTriangleFree := by
  constructor
  · intro h a b c hab hbc
    by_cases hac : R.toSimpleGraph.adj a c = true
    · exfalso
      exact h a b c ((R.toSimpleGraph_adj_iff _ _).mp hab)
        ((R.toSimpleGraph_adj_iff _ _).mp hbc)
        ((R.toSimpleGraph_adj_iff _ _).mp hac)
    · cases hval : R.toSimpleGraph.adj a c <;> simp_all
  · intro h a b c hab hbc hac
    have := h a b c ((R.toSimpleGraph_adj_iff _ _).mpr hab)
      ((R.toSimpleGraph_adj_iff _ _).mpr hbc)
    rw [((R.toSimpleGraph_adj_iff _ _).mpr hac)] at this
    cases this

theorem PropGraph.embedsInCompl_iff {m p : Nat} (G : PropGraph m) (R : PropGraph p) :
    G.EmbedsInCompl R ↔ G.toSimpleGraph.EmbedsInCompl R.toSimpleGraph := by
  constructor
  · rintro ⟨f, hinj, hmaps⟩
    refine ⟨f, hinj, fun u v huv => ?_⟩
    by_cases hbad : R.toSimpleGraph.adj (f u) (f v) = true
    · exfalso
      exact hmaps u v ((G.toSimpleGraph_adj_iff _ _).mp huv)
        ((R.toSimpleGraph_adj_iff _ _).mp hbad)
    · cases hv : R.toSimpleGraph.adj (f u) (f v) <;> simp_all
  · rintro ⟨f, hinj, hmaps⟩
    refine ⟨f, hinj, fun u v huv hbad => ?_⟩
    have := hmaps u v ((G.toSimpleGraph_adj_iff _ _).mpr huv)
    rw [(R.toSimpleGraph_adj_iff _ _).mpr hbad] at this
    cases this

def PropGraph.IsThreeGood {n : Nat} (G : PropGraph n) : Prop :=
  ∀ R : PropGraph (2 * n - 1), R.IsTriangleFree → G.EmbedsInCompl R

def SimpleGraph.IsThreeGood {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ R : SimpleGraph (2 * n - 1), R.IsTriangleFree → G.EmbedsInCompl R

/-- Exact `Erdos1182.F n`: largest `q ≤ n*(n-1)/2` such that every connected `n`-vertex graph with
    `≤ q` edges is `3`-good (matches `erdosproblems.com/1182` and `sntntHb/erdos-1182-upper-bound`). -/
noncomputable def F (n : Nat) : Nat :=
  ((List.range (n * (n - 1) / 2 + 1)).filter fun q =>
    letI := Classical.propDecidable
    decide (∀ G : PropGraph n, G.IsConnected → G.edgeCount ≤ q → G.IsThreeGood)).foldl max 0

/-! ### Basic List Counting, Pigeonhole, Sorting, and Cauchy–Schwarz -/

theorem sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.succ_mul]; omega

theorem sum_map_le {α : Type} (L : List α) (f g : α → Nat) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

theorem sum_map_le_const {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ L.length * c := by
  calc (L.map f).sum ≤ (L.map fun _ => c).sum := sum_map_le L f (fun _ => c) h
    _ = L.length * c := sum_map_const L c

theorem const_le_sum_map {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ L, c ≤ f x) : L.length * c ≤ (L.map f).sum := by
  calc L.length * c = (L.map fun _ => c).sum := (sum_map_const L c).symm
    _ ≤ (L.map f).sum := sum_map_le L (fun _ => c) f h

theorem list_pigeonhole_ge {α : Type} (L : List α) (f : α → Nat) (K : Nat)
    (hne : L ≠ []) (hsum : L.length * K ≤ (L.map f).sum) :
    ∃ x ∈ L, K ≤ f x := by
  apply Classical.byContradiction
  intro hno
  have hlt : ∀ x ∈ L, f x + 1 ≤ K := by
    intro x hx
    have : ¬ K ≤ f x := fun hk => hno ⟨x, hx, hk⟩
    omega
  have hbound : (L.map f).sum + L.length ≤ L.length * K := by
    calc (L.map f).sum + L.length
        = (L.map f).sum + (L.map fun _ => 1).sum := by rw [sum_map_const, Nat.mul_one]
      _ = (L.map fun x => f x + 1).sum := (sum_map_add L f (fun _ => 1)).symm
      _ ≤ (L.map fun _ => K).sum := sum_map_le L _ _ hlt
      _ = L.length * K := sum_map_const L K
  have hpos : 0 < L.length := by
    cases L with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  cases K with
  | zero =>
    rcases List.exists_mem_of_ne_nil L hne with ⟨x, hx⟩
    exact hno ⟨x, hx, Nat.zero_le _⟩
  | succ k =>
    omega

theorem list_pigeonhole_lt {α : Type} (L : List α) (f : α → Nat) (K : Nat)
    (hne : L ≠ []) (hsum : (L.map f).sum < L.length * K) :
    ∃ x ∈ L, f x < K := by
  apply Classical.byContradiction
  intro hno
  have hge : ∀ x ∈ L, K ≤ f x := by
    intro x hx
    apply Classical.byContradiction
    intro hk
    exact hno ⟨x, hx, Nat.lt_of_not_le hk⟩
  have h1 := const_le_sum_map L f K hge
  have h2 := hne
  exact absurd h2 (fun _ => absurd hsum (Nat.not_lt_of_ge h1))

theorem filter_add_filter_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter fun x => !(p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx] <;> omega

theorem filter_sum_partition {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    ((L.filter p).map f).sum + ((L.filter fun x => !(p x)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [hx, List.map_cons, List.sum_cons] <;> omega

theorem sum_map_split_fin {α : Type} (L : List α) (P : α → Bool) (f : α → Nat) :
    (L.map fun x => if P x then f x else 0).sum = ((L.filter P).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hx : P x <;> simp [List.map_cons, List.sum_cons, hx, ih]

theorem nodup_filter_of_nodup {α : Type} (L : List α) (p : α → Bool) (h : L.Nodup) :
    (L.filter p).Nodup :=
  h.filter p

theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x y : α} {L : List α}
    (hx : x ∈ L) (hne : x ≠ y) : x ∈ L.erase y := by
  induction L with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.erase_cons]
    split
    · next hz =>
      simp only [beq_iff_eq] at hz
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact False.elim (hne hz)
      · exact hmem
    · next hz =>
      simp only [beq_iff_eq] at hz
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)

theorem length_erase_of_mem {α : Type} [DecidableEq α] {y : α} {L : List α}
    (hy : y ∈ L) : (L.erase y).length + 1 = L.length := by
  have h1 := List.length_erase_of_mem hy
  have hpos : 0 < L.length := List.length_pos_of_mem hy
  omega

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (S T : List α), S.Nodup → (∀ x ∈ S, x ∈ T) → S.length ≤ T.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, T, hnd, hsub => by
    have hxT : x ∈ T := hsub x List.mem_cons_self
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_nxs : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ y ∈ xs, y ∈ T.erase x := fun y hy =>
      mem_erase_of_ne (hsub y (List.mem_cons_of_mem _ hy)) (fun heq => hx_nxs (heq ▸ hy))
    have ih := length_le_of_nodup_subset xs (T.erase x) hnd_xs hsub'
    have hlen := length_erase_of_mem hxT
    simp only [List.length_cons]
    omega

theorem filter_length_le_of_imp {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy hp => h y (List.mem_cons_of_mem _ hy) hp)
    have hx := h x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at * <;> omega

theorem filter_length_congr {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = q x) :
    (L.filter p).length = (L.filter q).length := by
  have h1 := filter_length_le_of_imp L p q (fun x hx hp => by rw [← h x hx]; exact hp)
  have h2 := filter_length_le_of_imp L q p (fun x hx hq => by rw [h x hx]; exact hq)
  omega

theorem filter_length_disjoint_add {α : Type} (L : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ L, !(p x && q x)) :
    (L.filter (fun x => p x || q x)).length = (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))
    have hx := hdisj x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem filter_length_union_le {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter (fun x => p x || q x)).length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

theorem filter_length_erase_ge {α : Type} [DecidableEq α] (L : List α) (p : α → Bool) (v : α) :
    (L.filter p).length ≤ ((L.erase v).filter p).length + 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.erase_cons]
    split
    · cases hp : p x <;> simp [hp] <;> omega
    · cases hp : p x <;> simp [hp] <;> omega

theorem fin_inject_of_card_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List α) (V : List β) (hU : U.Nodup) (hV : V.Nodup) (hle : U.length ≤ V.length) :
    ∃ M : List (α × β),
      M.length = U.length ∧
      (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧
      (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V) ∧
      (∀ x ∈ U, ∃ p ∈ M, p.1 = x) := by
  induction U generalizing V with
  | nil => exact ⟨[], by simp⟩
  | cons u us ih =>
    cases V with
    | nil => simp at hle
    | cons v vs =>
      have hU' := List.nodup_cons.mp hU
      have hV' := List.nodup_cons.mp hV
      have ih' := ih vs hU'.2 hV'.2 (by simp only [List.length_cons] at hle; omega)
      rcases ih' with ⟨M, hlen, hnd1, hnd2, hmem, hcov⟩
      refine ⟨(u, v) :: M, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · refine List.nodup_cons.mpr ⟨?_, hnd1⟩
        intro hu
        rcases List.mem_map.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
        exact hU'.1 (hmem _ hab).1
      · refine List.nodup_cons.mpr ⟨?_, hnd2⟩
        intro hv
        rcases List.mem_map.mp hv with ⟨⟨a, b⟩, hab, rfl⟩
        exact hV'.1 (hmem _ hab).2
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpm
        · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
        · have hm := hmem p hpm
          exact ⟨List.mem_cons_of_mem _ hm.1, List.mem_cons_of_mem _ hm.2⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxm
        · exact ⟨(_, v), List.mem_cons_self, rfl⟩
        · rcases hcov x hxm with ⟨p, hpm, hpx⟩
          exact ⟨p, List.mem_cons_of_mem _ hpm, hpx⟩

/-! ### Cauchy–Schwarz on `List` over `Int` and `Nat` -/

private theorem int_sum_map_add {α : Type} (L : List α) (f g : α → Int) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem int_sum_map_sub {α : Type} (L : List α) (f g : α → Int) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

private theorem int_sum_map_const {α : Type} (L : List α) (c : Int) :
    (L.map fun _ => c).sum = (L.length : Int) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp [List.map_cons, List.sum_cons, ih, Int.add_mul]
    omega

private theorem int_sum_map_mul_const {α : Type} (L : List α) (c : Int) (f : α → Int) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem int_sum_nonneg {α : Type} (L : List α) (f : α → Int) (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  have h : 0 ≤ z ∨ 0 ≤ -z := by omega
  rcases h with hz | hnz
  · exact Int.mul_nonneg hz hz
  · have := Int.mul_nonneg hnz hnz
    rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this

theorem int_cauchy_schwarz {α : Type} (L : List α) (f : α → Int) :
    (L.map f).sum * (L.map f).sum ≤ (L.length : Int) * (L.map fun x => f x * f x).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hsq_sum : 0 ≤ (xs.map fun y => (f x - f y) * (f x - f y)).sum :=
      int_sum_nonneg xs _ (fun y _ => int_sq_nonneg (f x - f y))
    have hexp : (xs.map fun y => (f x - f y) * (f x - f y)).sum =
        (xs.length : Int) * (f x * f x) - (f x * (xs.map f).sum + (xs.map f).sum * f x) +
        (xs.map fun y => f y * f y).sum := by
      have h1 : (xs.map fun y => (f x - f y) * (f x - f y)).sum =
          (xs.map fun y => (f x * f x + f y * f y) - (f x * f y + f y * f x)).sum := by
        congr 1; apply List.map_congr_left; intro y _; simp [Int.sub_mul, Int.mul_sub]; omega
      have h2a : (xs.map fun y => f x * f y).sum = f x * (xs.map f).sum :=
        int_sum_map_mul_const xs (f x) f
      have h2b : (xs.map fun y => f y * f x).sum = (xs.map f).sum * f x := by
        calc (xs.map fun y => f y * f x).sum
            = (xs.map fun y => f x * f y).sum := by
              congr 1; apply List.map_congr_left; intro y _; exact Int.mul_comm _ _
          _ = (xs.map f).sum * f x := by rw [h2a, Int.mul_comm]
      rw [h1, int_sum_map_sub, int_sum_map_add, int_sum_map_add, int_sum_map_const, h2a, h2b]
      omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hlen]
    have hquad : (xs.length : Int) * (f x * f x) - (f x * (xs.map f).sum + (xs.map f).sum * f x) +
        (xs.map fun y => f y * f y).sum ≥ 0 := by omega
    have hid : ((xs.length : Int) + 1) * (f x * f x + (xs.map fun y => f y * f y).sum) -
        (f x + (xs.map f).sum) * (f x + (xs.map f).sum) =
        ((xs.length : Int) * (xs.map fun y => f y * f y).sum - (xs.map f).sum * (xs.map f).sum) +
        ((xs.length : Int) * (f x * f x) - (f x * (xs.map f).sum + (xs.map f).sum * f x) +
          (xs.map fun y => f y * f y).sum) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    omega

theorem list_cauchy_schwarz {α : Type} (L : List α) (f : α → Nat) :
    (L.map f).sum * (L.map f).sum ≤ L.length * (L.map fun x => f x * f x).sum := by
  have hm1 : (L.map fun x => (f x : Int)).sum = ((L.map f).sum : Int) := by
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]
  have hm2 : (L.map fun x => (f x : Int) * (f x : Int)).sum =
      ((L.map fun x => f x * f x).sum : Int) := by
    clear hm1
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.map_cons, List.sum_cons, Int.natCast_mul, Int.natCast_add, ih]
  have h := int_cauchy_schwarz L (fun x => (f x : Int))
  rw [hm1, hm2, ← Int.natCast_mul, ← Int.natCast_mul] at h
  exact Int.ofNat_le.mp h

/-! ### Graph Degrees, Handshaking, Max Independent Set, and Sorting -/

theorem sum_sum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    (A.map fun x => (B.map fun y => f x y).sum).sum =
    (B.map fun y => (A.map fun x => f x y).sum).sum := by
  induction A with
  | nil => simp [sum_map_const]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add B (fun y => f x y) (fun y => (xs.map fun z => f z y).sum)]

theorem filter_length_eq_sum_ite {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map fun x => if p x then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [List.map_cons, List.sum_cons, hp, ih]; omega

theorem two_mul_edgeCount_eq_sum_deg {n : Nat} (G : SimpleGraph n) :
    2 * G.edgeCount = ((List.finRange n).map G.deg).sum := by
  have hpoint : ∀ u v : Fin n,
      (if decide (u.val < v.val) && G.adj u v then 1 else 0) +
      (if decide (v.val < u.val) && G.adj v u then 1 else 0) =
      (if G.adj u v then 1 else 0) := by
    intro u v
    by_cases hadj : G.adj u v = true
    · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      by_cases hlt : u.val < v.val
      · have hgt : ¬ (v.val < u.val) := by omega
        simp [hadj, hadj', hlt, hgt]
      · by_cases heq : u.val = v.val
        · have huv : u = v := Fin.ext heq
          subst huv
          rw [G.loopless] at hadj
          cases hadj
        · have hgt : v.val < u.val := by omega
          simp [hadj, hadj', hlt, hgt]
    · have hadj' : G.adj v u = false := by
        rw [G.symm]
        cases hv : G.adj u v <;> simp_all
      cases hv : G.adj u v <;> simp_all
  have h1 : G.edgeCount =
      ((List.finRange n).map fun u =>
        ((List.finRange n).map fun v => if decide (u.val < v.val) && G.adj u v then 1 else 0).sum).sum := by
    unfold SimpleGraph.edgeCount
    congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_ite _ _
  have h2 : G.edgeCount =
      ((List.finRange n).map fun u =>
        ((List.finRange n).map fun v => if decide (v.val < u.val) && G.adj v u then 1 else 0).sum).sum := by
    rw [h1]
    exact sum_sum_swap (List.finRange n) (List.finRange n) _
  have h3 : ((List.finRange n).map G.deg).sum =
      ((List.finRange n).map fun u =>
        ((List.finRange n).map fun v => if G.adj u v then 1 else 0).sum).sum := by
    congr 1; apply List.map_congr_left; intro u _; unfold SimpleGraph.deg; exact filter_length_eq_sum_ite _ _
  rw [h3]
  have hadd : G.edgeCount + G.edgeCount =
      ((List.finRange n).map fun u =>
        ((List.finRange n).map fun v =>
          (if decide (u.val < v.val) && G.adj u v then 1 else 0) +
          (if decide (v.val < u.val) && G.adj v u then 1 else 0)).sum).sum := by
    calc G.edgeCount + G.edgeCount
        = ((List.finRange n).map fun u =>
            ((List.finRange n).map fun v => if decide (u.val < v.val) && G.adj u v then 1 else 0).sum).sum +
          G.edgeCount := congrArg (· + G.edgeCount) h1
      _ = ((List.finRange n).map fun u =>
            ((List.finRange n).map fun v => if decide (u.val < v.val) && G.adj u v then 1 else 0).sum).sum +
          ((List.finRange n).map fun u =>
            ((List.finRange n).map fun v => if decide (v.val < u.val) && G.adj v u then 1 else 0).sum).sum :=
          congrArg _ h2
      _ = _ := by
        rw [← sum_map_add]
        congr 1; apply List.map_congr_left; intro u _; rw [← sum_map_add]
  have hswap : ((List.finRange n).map fun u =>
      ((List.finRange n).map fun v =>
        (if decide (u.val < v.val) && G.adj u v then 1 else 0) +
        (if decide (v.val < u.val) && G.adj v u then 1 else 0)).sum).sum =
      ((List.finRange n).map fun u =>
        ((List.finRange n).map fun v => if G.adj u v then 1 else 0).sum).sum := by
    congr 1; apply List.map_congr_left; intro u _; congr 1; apply List.map_congr_left; intro v _; exact hpoint u v
  omega

/-- Independent set predicate on a `Nodup` list of vertices in `R`. -/
def SimpleGraph.IsIndep {p : Nat} (R : SimpleGraph p) (S : List (Fin p)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, R.adj u v = false

theorem SimpleGraph.isIndep_nil {p : Nat} (R : SimpleGraph p) : R.IsIndep [] :=
  ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem SimpleGraph.isIndep_length_le {p : Nat} (R : SimpleGraph p) {S : List (Fin p)}
    (hS : R.IsIndep S) : S.length ≤ p := by
  have hsub : ∀ x ∈ S, x ∈ List.finRange p := fun x _ => List.mem_finRange x
  simpa [List.length_finRange] using length_le_of_nodup_subset S (List.finRange p) hS.1 hsub

/-- Existence of a maximum independent set in any `SimpleGraph p`. -/
theorem SimpleGraph.exists_maxIndep {p : Nat} (R : SimpleGraph p) :
    ∃ I : List (Fin p), R.IsIndep I ∧ ∀ S : List (Fin p), R.IsIndep S → S.length ≤ I.length := by
  suffices h : ∀ k : Nat, (∀ S : List (Fin p), R.IsIndep S → S.length ≤ k) →
      ∃ I : List (Fin p), R.IsIndep I ∧ ∀ S : List (Fin p), R.IsIndep S → S.length ≤ I.length by
    exact h p (fun S hS => R.isIndep_length_le hS)
  intro k
  induction k with
  | zero =>
    intro hle
    exact ⟨[], R.isIndep_nil, fun S hS => by have := hle S hS; omega⟩
  | succ k ih =>
    intro hle
    by_cases hex : ∃ I : List (Fin p), R.IsIndep I ∧ I.length = k + 1
    · rcases hex with ⟨I, hI, hlen⟩
      exact ⟨I, hI, fun S hS => by have := hle S hS; omega⟩
    · apply ih
      intro S hS
      have h1 := hle S hS
      by_cases h2 : S.length = k + 1
      · exact False.elim (hex ⟨S, hS, h2⟩)
      · omega

theorem SimpleGraph.deg_le_indep_of_triangleFree {p : Nat} (R : SimpleGraph p)
    (htf : R.IsTriangleFree) (v : Fin p) :
    R.IsIndep ((List.finRange p).filter (fun u => R.adj v u)) := by
  refine ⟨(List.nodup_finRange p).filter _, ?_⟩
  intro a ha b hb
  simp only [List.mem_filter, List.mem_finRange, true_and] at ha hb
  exact htf a v b (by rw [R.symm]; exact ha) hb

/-- Insertion sort into descending order by key `w : α → Nat`. -/
def insertDesc {α : Type} (w : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if w x ≥ w y then x :: y :: ys else y :: insertDesc w x ys

def sortDesc {α : Type} (w : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertDesc w x (sortDesc w xs)

theorem mem_insertDesc {α : Type} (w : α → Nat) (x y : α) (L : List α) :
    y ∈ insertDesc w x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertDesc]
  | cons z zs ih =>
    simp only [insertDesc]
    split
    · constructor
      · intro h; rcases List.mem_cons.mp h with rfl | h1; exact Or.inl rfl; exact Or.inr h1
      · intro h; rcases h with rfl | h1; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h1
    · constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | h1
        · exact Or.inr List.mem_cons_self
        · rcases (ih.mp h1) with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro h
        rcases h with rfl | h1
        · exact List.mem_cons_of_mem _ (ih.mpr (Or.inl rfl))
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.mpr (Or.inr h2))

theorem mem_sortDesc {α : Type} (w : α → Nat) (y : α) (L : List α) :
    y ∈ sortDesc w L ↔ y ∈ L := by
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, mem_insertDesc, ih]

theorem nodup_insertDesc {α : Type} (w : α → Nat) {x : α} {L : List α}
    (hx : x ∉ L) (hL : L.Nodup) : (insertDesc w x L).Nodup := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp hL
    have hx_ne : x ≠ y := fun h => hx (by simp [h])
    have hx_nys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [insertDesc]
    split
    · exact List.nodup_cons.mpr ⟨hx, hL⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hx_nys hnd.2⟩
      intro hy
      rw [mem_insertDesc] at hy
      rcases hy with rfl | hy
      · exact hx_ne rfl
      · exact hnd.1 hy

theorem nodup_sortDesc {α : Type} (w : α → Nat) {L : List α} (hL : L.Nodup) :
    (sortDesc w L).Nodup := by
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hL
    exact nodup_insertDesc w (fun hx => hnd.1 ((mem_sortDesc w x xs).mp hx)) (ih hnd.2)

theorem length_insertDesc {α : Type} (w : α → Nat) (x : α) (L : List α) :
    (insertDesc w x L).length = L.length + 1 := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split <;> simp [List.length_cons, ih]

theorem length_sortDesc {α : Type} (w : α → Nat) (L : List α) :
    (sortDesc w L).length = L.length := by
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, length_insertDesc, ih]

theorem insertDesc_pairwise {α : Type} (w : α → Nat) (x : α) (L : List α)
    (hL : L.Pairwise (fun a b => w a ≥ w b)) :
    (insertDesc w x L).Pairwise (fun a b => w a ≥ w b) := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    have hp := List.pairwise_cons.mp hL
    simp only [insertDesc]
    split
    · next hxy =>
      refine List.pairwise_cons.mpr ⟨?_, hL⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact Nat.le_trans (hp.1 z hzs) hxy
    · next hxy =>
      have hyx : w y ≥ w x := by omega
      refine List.pairwise_cons.mpr ⟨?_, ih hp.2⟩
      intro z hz
      rw [mem_insertDesc] at hz
      rcases hz with rfl | hzs
      · exact hyx
      · exact hp.1 z hzs

theorem sortDesc_pairwise {α : Type} (w : α → Nat) (L : List α) :
    (sortDesc w L).Pairwise (fun a b => w a ≥ w b) := by
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_pairwise w x (sortDesc w xs) ih

theorem list_perm_sum {L1 L2 : List Nat} (h : L1.Perm L2) : L1.sum = L2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.sum_cons, ih]
  | swap _ _ _ => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_map_sortDesc {α : Type} (w : α → Nat) (f : α → Nat) (L : List α) :
    ((sortDesc w L).map f).sum = (L.map f).sum := by
  have hperm : ∀ x (M : List α), (insertDesc w x M).Perm (x :: M) := by
    intro x M
    induction M with
    | nil => simp [insertDesc]
    | cons y ys ih =>
      simp only [insertDesc]
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih =>
    simp only [sortDesc]
    have hp := list_perm_sum ((hperm x (sortDesc w xs)).map f)
    rw [hp, List.map_cons, List.sum_cons, ih]
    simp [List.map_cons, List.sum_cons]

/-- Prefix sum dominance for descending sorted lists: taking the top `m` elements captures
    at least `m / L.length` of the total weight. -/
theorem sum_take_sortDesc_ge {α : Type} (w : α → Nat) (L : List α) (m : Nat)
    (hm : m ≤ L.length) :
    m * (L.map w).sum ≤ L.length * (((sortDesc w L).take m).map w).sum := by
  let S := sortDesc w L
  let S₁ := S.take m
  let S₂ := S.drop m
  have hS_len : S.length = L.length := length_sortDesc w L
  have hS_sum : (S.map w).sum = (L.map w).sum := sum_map_sortDesc w w L
  have hsplit : S₁ ++ S₂ = S := List.take_append_drop m S
  have hS₁_len : S₁.length = m := List.length_take_of_le (by omega)
  have hS₂_len : S₁.length + S₂.length = L.length := by
    have h1 := congrArg List.length hsplit
    rw [List.length_append] at h1
    omega
  have hdom : ∀ a ∈ S₁, ∀ b ∈ S₂, w b ≤ w a := by
    have hpw : (S₁ ++ S₂).Pairwise (fun a b => w a ≥ w b) := by
      rw [hsplit]; exact sortDesc_pairwise w L
    exact (List.pairwise_append.mp hpw).2.2
  have hcross : S₁.length * (S₂.map w).sum ≤ S₂.length * (S₁.map w).sum := by
    have h1 : (S₁.map fun _ => (S₂.map w).sum).sum ≤ (S₁.map fun a => S₂.length * w a).sum := by
      apply sum_map_le
      intro a ha
      exact sum_map_le_const S₂ w (w a) (fun b hb => hdom a ha b hb)
    have h2 : (S₁.map fun _ => (S₂.map w).sum).sum = S₁.length * (S₂.map w).sum := sum_map_const _ _
    have h3 : (S₁.map fun a => S₂.length * w a).sum = S₂.length * (S₁.map w).sum := by
      clear h1 h2 hdom hS₂_len hS₁_len hsplit
      induction S₁ with
      | nil => simp
      | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    omega
  have hsum_split : (L.map w).sum = (S₁.map w).sum + (S₂.map w).sum := by
    rw [← hS_sum, ← hsplit, List.map_append, List.sum_append]
  have hmul : S₁.length * (S₁.map w).sum + S₁.length * (S₂.map w).sum ≤
      S₁.length * (S₁.map w).sum + S₂.length * (S₁.map w).sum := by omega
  rw [← Nat.mul_add, ← hsum_split, ← Nat.add_mul, hS₂_len] at hmul
  rw [hS₁_len] at hmul
  exact hmul

/-! ## Section 2: Hall's Marriage Theorem (Deficiency Form), König Degree-Cap, and Tuple Averaging -/

/-- Neighborhood of a left-hand subset `S` inside `V`. -/
def bipNbr {α β : Type} (E : α → β → Bool) (S : List α) (V : List β) : List β :=
  V.filter fun y => S.any fun x => E x y

theorem bipNbr_nodup {α β : Type} (E : α → β → Bool) (S : List α) (V : List β) (hV : V.Nodup) :
    (bipNbr E S V).Nodup :=
  hV.filter _

theorem mem_bipNbr {α β : Type} (E : α → β → Bool) (S : List α) (V : List β) (y : β) :
    y ∈ bipNbr E S V ↔ y ∈ V ∧ ∃ x ∈ S, E x y = true := by
  simp [bipNbr, List.mem_filter, List.any_eq_true]

theorem bipNbr_mono {α β : Type} (E : α → β → Bool) (S₁ S₂ : List α) (V : List β)
    (h : ∀ x ∈ S₁, x ∈ S₂) : (bipNbr E S₁ V).length ≤ (bipNbr E S₂ V).length := by
  apply filter_length_le_of_imp
  intro y _ hy
  rw [List.any_eq_true] at hy ⊢
  rcases hy with ⟨x, hx, he⟩
  exact ⟨x, h x hx, he⟩

theorem notMem_erase_of_nodup {α : Type} [DecidableEq α] {v : α} :
    ∀ {V : List α}, V.Nodup → v ∉ V.erase v
  | [], _ => by simp
  | z :: zs, hV => by
    have hndZ := List.nodup_cons.mp hV
    simp only [List.erase_cons]
    split
    · next hz =>
      simp only [beq_iff_eq] at hz
      subst hz
      exact hndZ.1
    · next hz =>
      simp only [beq_iff_eq] at hz
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hzs
      · exact hz rfl
      · exact notMem_erase_of_nodup hndZ.2 hzs

/-- Halmos–Vaughan Hall's Marriage Theorem on arbitrary `Nodup` lists `U`, `V`. -/
theorem hall_marriage {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) :
    ∀ (k : Nat) (U : List α) (V : List β),
      U.length ≤ k → U.Nodup → V.Nodup →
      (∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ U) → S.length ≤ (bipNbr E S V).length) →
      ∃ M : List (α × β),
        M.length = U.length ∧
        (M.map Prod.fst).Nodup ∧
        (M.map Prod.snd).Nodup ∧
        (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V ∧ E p.1 p.2 = true) := by
  intro k
  induction k with
  | zero =>
    intro U V hlen _ _ _
    cases U with
    | nil => exact ⟨[], by simp⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro U V hlen hU hV hHall
    cases U with
    | nil => exact ⟨[], by simp⟩
    | cons u₀ us =>
      by_cases hcrit : ∃ S₀ : List α, S₀.Nodup ∧ S₀ ≠ [] ∧ S₀.length < (u₀ :: us).length ∧
          (∀ x ∈ S₀, x ∈ u₀ :: us) ∧ (bipNbr E S₀ V).length ≤ S₀.length
      · -- Case B: proper nonempty critical block `S₀`
        rcases hcrit with ⟨S₀, hS₀nd, hS₀ne, hS₀lt, hS₀sub, hS₀le⟩
        let V₀ := bipNbr E S₀ V
        have hV₀nd : V₀.Nodup := bipNbr_nodup E S₀ V hV
        have hS₀eq : V₀.length = S₀.length := by
          have h1 := hHall S₀ hS₀nd hS₀sub
          dsimp only [V₀] at *
          omega
        have hS₀le_k : S₀.length ≤ k := by simp only [List.length_cons] at hS₀lt hlen; omega
        have hHall₀ : ∀ T : List α, T.Nodup → (∀ x ∈ T, x ∈ S₀) →
            T.length ≤ (bipNbr E T V₀).length := by
          intro T hTnd hTsub
          have hlen_eq : (bipNbr E T V₀).length = (bipNbr E T V).length := by
            have hle1 : (bipNbr E T V₀).length ≤ (bipNbr E T V).length := by
              apply length_le_of_nodup_subset _ _ (hV₀nd.filter _)
              intro y hy
              change y ∈ bipNbr E T V₀ at hy
              rw [mem_bipNbr] at hy ⊢
              exact ⟨((mem_bipNbr _ _ _ _).mp hy.1).1, hy.2⟩
            have hle2 : (bipNbr E T V).length ≤ (bipNbr E T V₀).length := by
              apply length_le_of_nodup_subset _ _ (hV.filter _)
              intro y hy
              change y ∈ bipNbr E T V at hy
              rw [mem_bipNbr] at hy ⊢
              rcases hy with ⟨hyV, x, hxT, he⟩
              exact ⟨(mem_bipNbr _ _ _ _).mpr ⟨hyV, x, hTsub x hxT, he⟩, x, hxT, he⟩
            omega
          rw [hlen_eq]
          exact hHall T hTnd (fun x hx => hS₀sub x (hTsub x hx))
        rcases ih S₀ V₀ hS₀le_k hS₀nd hV₀nd hHall₀ with ⟨M₀, hM₀len, hM₀1, hM₀2, hM₀mem⟩
        let U₁ := (u₀ :: us).filter fun x => !(x ∈ S₀)
        let V₁ := V.filter fun y => !(y ∈ V₀)
        have hU₁nd : U₁.Nodup := hU.filter _
        have hV₁nd : V₁.Nodup := hV.filter _
        have hS₀_pos : 0 < S₀.length := by
          cases S₀ with
          | nil => exact absurd rfl hS₀ne
          | cons _ _ => simp
        have hU₁len : U₁.length + S₀.length = (u₀ :: us).length := by
          have hpart := filter_add_filter_not (u₀ :: us) (fun x => decide (x ∈ S₀))
          have heq1 : ((u₀ :: us).filter fun x => decide (x ∈ S₀)).length = S₀.length := by
            have hle1 : ((u₀ :: us).filter fun x => decide (x ∈ S₀)).length ≤ S₀.length :=
              length_le_of_nodup_subset _ _ (hU.filter _) (by
                intro x hx
                simp only [List.mem_filter, decide_eq_true_eq] at hx
                exact hx.2)
            have hle2 : S₀.length ≤ ((u₀ :: us).filter fun x => decide (x ∈ S₀)).length :=
              length_le_of_nodup_subset _ _ hS₀nd (by
                intro x hx
                simp only [List.mem_filter, decide_eq_true_eq]
                exact ⟨hS₀sub x hx, hx⟩)
            omega
          have heq2 : U₁.length = ((u₀ :: us).filter fun x => !(decide (x ∈ S₀))).length := by
            apply filter_length_congr; intro x _; simp
          omega
        have hU₁le_k : U₁.length ≤ k := by omega
        have hHall₁ : ∀ T : List α, T.Nodup → (∀ x ∈ T, x ∈ U₁) →
            T.length ≤ (bipNbr E T V₁).length := by
          intro T hTnd hTsub
          have hdisj_TS : ∀ x ∈ T, x ∉ S₀ := by
            intro x hxT
            have := hTsub x hxT
            simp only [U₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at this
            exact this.2
          have hSTnd : (S₀ ++ T).Nodup := by
            rw [List.nodup_append]
            refine ⟨hS₀nd, hTnd, fun a ha b hb heq => hdisj_TS b hb (heq ▸ ha)⟩
          have hSTsub : ∀ x ∈ S₀ ++ T, x ∈ u₀ :: us := by
            intro x hx
            rcases List.mem_append.mp hx with hxS | hxT
            · exact hS₀sub x hxS
            · have := hTsub x hxT
              simp only [U₁, List.mem_filter] at this
              exact this.1
          have hST := hHall (S₀ ++ T) hSTnd hSTsub
          have hN_split : (bipNbr E (S₀ ++ T) V).length ≤ V₀.length + (bipNbr E T V₁).length := by
            have hsubV : ∀ y ∈ bipNbr E (S₀ ++ T) V,
                y ∈ V₀ ++ bipNbr E T V₁ := by
              intro y hy
              rw [mem_bipNbr] at hy
              rcases hy with ⟨hyV, x, hxST, he⟩
              by_cases hyV₀ : y ∈ V₀
              · exact List.mem_append_left _ hyV₀
              · apply List.mem_append_right
                rw [mem_bipNbr]
                refine ⟨by simp only [V₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]; exact ⟨hyV, hyV₀⟩, ?_⟩
                rcases List.mem_append.mp hxST with hxS | hxT
                · exfalso; exact hyV₀ ((mem_bipNbr _ _ _ _).mpr ⟨hyV, x, hxS, he⟩)
                · exact ⟨x, hxT, he⟩
            have hnd_app : (V₀ ++ bipNbr E T V₁).Nodup := by
              rw [List.nodup_append]
              refine ⟨hV₀nd, hV₁nd.filter _, fun a ha b hb heq => ?_⟩
              rw [mem_bipNbr] at hb
              simp only [V₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hb
              exact hb.1.2 (heq ▸ ha)
            calc (bipNbr E (S₀ ++ T) V).length
                ≤ (V₀ ++ bipNbr E T V₁).length :=
                  length_le_of_nodup_subset _ _ (hV.filter _) hsubV
              _ = V₀.length + (bipNbr E T V₁).length := List.length_append
          rw [List.length_append] at hST
          omega
        rcases ih U₁ V₁ hU₁le_k hU₁nd hV₁nd hHall₁ with ⟨M₁, hM₁len, hM₁1, hM₁2, hM₁mem⟩
        refine ⟨M₀ ++ M₁, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, hM₀len, hM₁len, Nat.add_comm S₀.length U₁.length]
          exact hU₁len
        · rw [List.map_append, List.nodup_append]
          refine ⟨hM₀1, hM₁1, fun a ha b hb heq => ?_⟩
          rcases List.mem_map.mp ha with ⟨p, hpM₀, rfl⟩
          rcases List.mem_map.mp hb with ⟨q, hqM₁, rfl⟩
          have hp1 := (hM₀mem p hpM₀).1
          have hq1 := (hM₁mem q hqM₁).1
          simp only [U₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hq1
          exact hq1.2 (heq ▸ hp1)
        · rw [List.map_append, List.nodup_append]
          refine ⟨hM₀2, hM₁2, fun a ha b hb heq => ?_⟩
          rcases List.mem_map.mp ha with ⟨p, hpM₀, rfl⟩
          rcases List.mem_map.mp hb with ⟨q, hqM₁, rfl⟩
          have hp2 := (hM₀mem p hpM₀).2.1
          have hq2 := (hM₁mem q hqM₁).2.1
          simp [V₁, List.mem_filter] at hq2
          exact hq2.2 (heq ▸ hp2)
        · intro p hp
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · have hm := hM₀mem p hp₀
            exact ⟨hS₀sub _ hm.1, ((mem_bipNbr _ _ _ _).mp hm.2.1).1, hm.2.2⟩
          · have hm := hM₁mem p hp₁
            simp only [U₁, V₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hm
            exact ⟨hm.1.1, hm.2.1.1, hm.2.2⟩
      · -- Case A: every proper nonempty `S` has surplus `≥ 1`
        have hsing := hHall [u₀] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
          (fun x hx => by simp at hx; subst hx; exact List.mem_cons_self)
        have hnbr_ne : bipNbr E [u₀] V ≠ [] := by
          intro hnil
          rw [hnil] at hsing
          simp at hsing
        rcases List.exists_mem_of_ne_nil _ hnbr_ne with ⟨v₀, hv₀⟩
        rw [mem_bipNbr] at hv₀
        rcases hv₀ with ⟨hv₀V, x₀, hx₀, he₀⟩
        simp only [List.mem_singleton] at hx₀
        rw [hx₀] at he₀
        have hus_nd : us.Nodup := (List.nodup_cons.mp hU).2
        have hu₀_nus : u₀ ∉ us := (List.nodup_cons.mp hU).1
        have hV'_nd : (V.erase v₀).Nodup := hV.erase v₀
        have hus_le : us.length ≤ k := by simp only [List.length_cons] at hlen; omega
        have hHall' : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ us) →
            S.length ≤ (bipNbr E S (V.erase v₀)).length := by
          intro S hSnd hSsub
          cases S with
          | nil => simp
          | cons s ss =>
            have hS_ne : s :: ss ≠ [] := List.cons_ne_nil _ _
            have hS_sub_full : ∀ x ∈ s :: ss, x ∈ u₀ :: us := fun x hx =>
              List.mem_cons_of_mem _ (hSsub x hx)
            have hS_lt : (s :: ss).length < (u₀ :: us).length := by
              have := length_le_of_nodup_subset (s :: ss) us hSnd hSsub
              simp only [List.length_cons] at this ⊢
              omega
            have hsur : (s :: ss).length + 1 ≤ (bipNbr E (s :: ss) V).length := by
              have : ¬ (bipNbr E (s :: ss) V).length ≤ (s :: ss).length := by
                intro hle
                exact hcrit ⟨s :: ss, hSnd, hS_ne, hS_lt, hS_sub_full, hle⟩
              omega
            have her : (bipNbr E (s :: ss) V).length ≤ (bipNbr E (s :: ss) (V.erase v₀)).length + 1 := by
              have hcongr : bipNbr E (s :: ss) (V.erase v₀) =
                  (V.erase v₀).filter (fun y => (s :: ss).any fun x => E x y) := rfl
              rw [hcongr]
              exact filter_length_erase_ge V _ v₀
            simp only [List.length_cons] at hsur ⊢
            omega
        rcases ih us (V.erase v₀) hus_le hus_nd hV'_nd hHall' with ⟨M, hMlen, hM1, hM2, hMmem⟩
        have hv₀_not_er : v₀ ∉ V.erase v₀ := notMem_erase_of_nodup hV
        refine ⟨(u₀, v₀) :: M, by simp [hMlen], ?_, ?_, ?_⟩
        · refine List.nodup_cons.mpr ⟨?_, hM1⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨p, hpM, rfl⟩
          exact hu₀_nus (hMmem p hpM).1
        · refine List.nodup_cons.mpr ⟨?_, hM2⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨p, hpM, rfl⟩
          have hv_er := (hMmem p hpM).2.1
          exact hv₀_not_er hv_er
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpM
          · exact ⟨List.mem_cons_self, hv₀V, he₀⟩
          · have hm := hMmem p hpM
            exact ⟨List.mem_cons_of_mem _ hm.1, List.mem_of_mem_erase hm.2.1, hm.2.2⟩

/-- Deficiency Hall: if every `S ⊆ U` satisfies `|S| ≤ |N_V(S)| + d` (`d ≤ |U|`),
    then `E` contains a matching of size `|U| - d`. -/
theorem hall_deficiency {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) (U : List α) (V : List β) (d : Nat)
    (hU : U.Nodup) (hV : V.Nodup) (hd : d ≤ U.length)
    (hHall : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ U) → S.length ≤ (bipNbr E S V).length + d) :
    ∃ M : List (α × β),
      M.length ≥ U.length - d ∧
      (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧
      (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V ∧ E p.1 p.2 = true) := by
  let V_aug : List (Sum β (Fin d)) := V.map Sum.inl ++ (List.finRange d).map Sum.inr
  let E_aug : α → Sum β (Fin d) → Bool := fun x y =>
    match y with
    | Sum.inl b => E x b
    | Sum.inr _ => true
  have hnodup_map_inj : ∀ {γ δ : Type} {f : γ → δ} {L : List γ},
      Function.Injective f → L.Nodup → (L.map f).Nodup := by
    intro γ δ f L hinj hL
    induction L with
    | nil => simp
    | cons x xs ih =>
      have hnd := List.nodup_cons.mp hL
      refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
      exact hnd.1 ((hinj hyx) ▸ hy)
  have hV_aug : V_aug.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup_map_inj (fun _ _ h => Sum.inl.inj h) hV,
      hnodup_map_inj (fun _ _ h => Sum.inr.inj h) (List.nodup_finRange d), ?_⟩
    intro a ha b hb heq
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    cases heq
  have hHall_aug : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ U) →
      S.length ≤ (bipNbr E_aug S V_aug).length := by
    intro S hSnd hSsub
    cases S with
    | nil => simp
    | cons s ss =>
      have hsub_len : (bipNbr E_aug (s :: ss) V_aug).length =
          (bipNbr E (s :: ss) V).length + d := by
        unfold bipNbr
        rw [List.filter_append, List.length_append]
        have hl1 : ((V.map Sum.inl).filter fun y => (s :: ss).any fun x => E_aug x y).length =
            (V.filter fun y => (s :: ss).any fun x => E x y).length := by
          rw [List.filter_map, List.length_map]
          apply filter_length_congr
          intro b _
          simp [E_aug]
        have hl2 : (((List.finRange d).map Sum.inr).filter fun y =>
            (s :: ss).any fun x => E_aug x y).length = d := by
          rw [List.filter_map, List.length_map]
          have hall_true : (List.finRange d).filter
              ((fun y => (s :: ss).any fun x => E_aug x y) ∘ Sum.inr) = List.finRange d := by
            rw [List.filter_eq_self]
            intro z _
            simp only [Function.comp_apply, List.any_eq_true]
            exact ⟨s, List.mem_cons_self, rfl⟩
          rw [hall_true, List.length_finRange]
        rw [hl1, hl2]
      rw [hsub_len]
      exact hHall (s :: ss) hSnd hSsub
  rcases hall_marriage E_aug U.length U V_aug (Nat.le_refl _) hU hV_aug hHall_aug with
    ⟨M_aug, hMlen, hM1, hM2, hMmem⟩
  let M_real := M_aug.filterMap fun p =>
    match p.2 with
    | Sum.inl b => some (p.1, b)
    | Sum.inr _ => none
  let M_dum := M_aug.filter fun p =>
    match p.2 with
    | Sum.inl _ => false
    | Sum.inr _ => true
  have hM_dum_le : M_dum.length ≤ d := by
    have hnd_d : (M_dum.map Prod.snd).Nodup := by
      have hfm : M_dum.map Prod.snd =
          (M_aug.map Prod.snd).filter (fun y => match y with | Sum.inl _ => false | Sum.inr _ => true) := by
        clear hMlen hM1 hM2 hMmem
        dsimp only [M_dum]
        induction M_aug with
        | nil => rfl
        | cons p ps ih =>
          rcases p with ⟨u, y⟩
          cases y <;> simp [ih]
      rw [hfm]
      exact hM2.filter _
    have hle_map := length_le_of_nodup_subset (M_dum.map Prod.snd) ((List.finRange d).map Sum.inr) hnd_d
      (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨⟨u, yv⟩, hp, rfl⟩
        simp [M_dum, List.mem_filter] at hp
        rcases hp with ⟨hpM, hpR⟩
        have hpin := (hMmem (u, yv) hpM).2.1
        cases yv with
        | inl b => simp at hpR
        | inr j => exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    simp only [List.length_map, List.length_finRange] at hle_map
    exact hle_map
  have hpart : M_real.length + M_dum.length = M_aug.length := by
    clear hMlen hM1 hM2 hMmem hM_dum_le
    dsimp only [M_real, M_dum]
    induction M_aug with
    | nil => simp
    | cons p ps ih =>
      rcases p with ⟨u, y⟩
      cases y <;> simp <;> omega
  refine ⟨M_real, by omega, ?_, ?_, ?_⟩
  · have hsub : M_real.map Prod.fst =
        (M_aug.filterMap fun p => match p.2 with | Sum.inl _ => some p.1 | Sum.inr _ => none) := by
      clear hMlen hM1 hM2 hMmem hM_dum_le hpart
      dsimp only [M_real]
      induction M_aug with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨u, y⟩
        cases y <;> simp [ih]
    have hnd_fm : ∀ {L : List (α × Sum β (Fin d))}, (L.map Prod.fst).Nodup →
        (L.filterMap fun p => match p.2 with | Sum.inl _ => some p.1 | Sum.inr _ => none).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        have hnd := List.nodup_cons.mp hL
        rcases p with ⟨u, y⟩
        cases y with
        | inl b =>
          rw [List.filterMap_cons]
          refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          rcases hmem with ⟨⟨u', y'⟩, hqps, hq⟩
          cases y' with
          | inl b' =>
            simp at hq
            subst hq
            exact hnd.1 (List.mem_map.mpr ⟨(u', Sum.inl b'), hqps, rfl⟩)
          | inr j => simp at hq
        | inr j =>
          rw [List.filterMap_cons]
          exact ih hnd.2
    rw [hsub]
    exact hnd_fm hM1
  · have hsub : M_real.map Prod.snd =
        (M_aug.filterMap fun p => match p.2 with | Sum.inl b => some b | Sum.inr _ => none) := by
      clear hMlen hM1 hM2 hMmem hM_dum_le hpart
      dsimp only [M_real]
      induction M_aug with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨u, y⟩
        cases y <;> simp [ih]
    have hnd_fm : ∀ {L : List (α × Sum β (Fin d))}, (L.map Prod.snd).Nodup →
        (L.filterMap fun p => match p.2 with | Sum.inl b => some b | Sum.inr _ => none).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        have hnd := List.nodup_cons.mp hL
        rcases p with ⟨u, y⟩
        cases y with
        | inl b =>
          rw [List.filterMap_cons]
          refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          rcases hmem with ⟨⟨u', y'⟩, hqps, hq⟩
          cases y' with
          | inl b' =>
            simp at hq
            subst hq
            exact hnd.1 (List.mem_map.mpr ⟨(u', Sum.inl b'), hqps, rfl⟩)
          | inr j => simp at hq
        | inr j =>
          rw [List.filterMap_cons]
          exact ih hnd.2
    rw [hsub]
    exact hnd_fm hM2
  · intro p hp
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨⟨u, y⟩, hqM, hq⟩
    have hqm := hMmem (u, y) hqM
    cases y with
    | inl b =>
      simp at hq
      subst hq
      have hv := hqm.2.1
      simp only [V_aug, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨b', hb', heq⟩ | ⟨j, _, heq⟩
      · exact ⟨hqm.1, (Sum.inl.inj heq) ▸ hb', hqm.2.2⟩
      · cases heq
    | inr j => simp at hq

/-- König degree-cap bipartite matching corollary:
    If every vertex on both sides has degree `≤ Δ` and `|E| > (r - 1) * Δ` (`r ≤ |U|`),
    then there is a matching of size `≥ r`. -/
theorem bipartite_matching_of_edge_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) (U : List α) (V : List β) (r Δ : Nat)
    (hU : U.Nodup) (hV : V.Nodup) (hr : r ≤ U.length)
    (hdegL : ∀ u ∈ U, (V.filter fun v => E u v).length ≤ Δ)
    (hdegR : ∀ v ∈ V, (U.filter fun u => E u v).length ≤ Δ)
    (hE : (r - 1) * Δ < (U.map fun u => (V.filter fun v => E u v).length).sum) :
    ∃ M : List (α × β),
      M.length ≥ r ∧
      (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧
      (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V ∧ E p.1 p.2 = true) := by
  have hHall : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ U) →
      S.length ≤ (bipNbr E S V).length + (U.length - r) := by
    intro S hSnd hSsub
    let S_comp := U.filter fun x => !(x ∈ S)
    have hS_split : S.length + S_comp.length = U.length := by
      have hpart := filter_add_filter_not U (fun x => decide (x ∈ S))
      have heq1 : (U.filter fun x => decide (x ∈ S)).length = S.length := by
        have h1 : (U.filter fun x => decide (x ∈ S)).length ≤ S.length :=
          length_le_of_nodup_subset _ _ (hU.filter _) (fun x hx => (List.mem_filter.mp hx).2 |> fun h => by simp at h; exact h)
        have h2 : S.length ≤ (U.filter fun x => decide (x ∈ S)).length :=
          length_le_of_nodup_subset _ _ hSnd (fun x hx => List.mem_filter.mpr ⟨hSsub x hx, by simp [hx]⟩)
        omega
      have heq2 : S_comp.length = (U.filter fun x => !(decide (x ∈ S))).length :=
        filter_length_congr U _ _ (fun x _ => by simp)
      omega
    have hE_upper : (U.map fun u => (V.filter fun v => E u v).length).sum ≤
        (S_comp.length + (bipNbr E S V).length) * Δ := by
      -- Partition E into u ∈ S_comp (degL ≤ Δ) and u ∈ U \ S_comp (all neighbors lie in bipNbr E S V, degR ≤ Δ)
      have hsum_part := filter_sum_partition U (fun x => decide (x ∈ S))
        (fun u => (V.filter fun v => E u v).length)
      have hcomp_eq : ((U.filter fun x => !(decide (x ∈ S))).map
          fun u => (V.filter fun v => E u v).length).sum ≤ S_comp.length * Δ := by
        have hlen_c : (U.filter fun x => !(decide (x ∈ S))).length = S_comp.length :=
          filter_length_congr U _ _ (fun x _ => by simp)
        rw [← hlen_c]
        apply sum_map_le_const
        intro u hu
        exact hdegL u (List.mem_filter.mp hu).1
      have hS_edges : ((U.filter fun x => decide (x ∈ S)).map
          fun u => (V.filter fun v => E u v).length).sum ≤ (bipNbr E S V).length * Δ := by
        let US := U.filter fun x => decide (x ∈ S)
        have h1 : (US.map fun u => (V.filter fun v => E u v).length).sum ≤
            (US.map fun u => ((bipNbr E S V).filter fun v => E u v).length).sum := by
          apply sum_map_le
          intro u hu
          apply length_le_of_nodup_subset _ _ (hV.filter _)
          intro v hv
          rw [List.mem_filter] at hv ⊢
          have huS : u ∈ S := by
            have := (List.mem_filter.mp hu).2
            simp at this
            exact this
          exact ⟨(mem_bipNbr E S V v).mpr ⟨hv.1, u, huS, hv.2⟩, hv.2⟩
        have h2 : (US.map fun u => ((bipNbr E S V).filter fun v => E u v).length).sum =
            ((bipNbr E S V).map fun v => (US.filter fun u => E u v).length).sum := by
          have ha : ∀ (A : List α) (B : List β),
              (A.map fun u => (B.filter fun v => E u v).length).sum =
              (A.map fun u => (B.map fun v => if E u v then 1 else 0).sum).sum := by
            intro A B; congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_ite B (E u)
          have hb : ∀ (A : List α) (B : List β),
              (B.map fun v => (A.filter fun u => E u v).length).sum =
              (B.map fun v => (A.map fun u => if E u v then 1 else 0).sum).sum := by
            intro A B; congr 1; apply List.map_congr_left; intro v _; exact filter_length_eq_sum_ite A (fun u => E u v)
          rw [ha US (bipNbr E S V), hb US (bipNbr E S V)]
          exact sum_sum_swap US (bipNbr E S V) (fun u v => if E u v then 1 else 0)
        have h3 : ((bipNbr E S V).map fun v => (US.filter fun u => E u v).length).sum ≤
            (bipNbr E S V).length * Δ := by
          apply sum_map_le_const
          intro v hv
          have hvV : v ∈ V := ((mem_bipNbr E S V v).mp hv).1
          have hsub : (US.filter fun u => E u v).length ≤ (U.filter fun u => E u v).length := by
            apply length_le_of_nodup_subset _ _ ((hU.filter _).filter _)
            intro u hu
            rw [List.mem_filter] at hu ⊢
            exact ⟨(List.mem_filter.mp hu.1).1, hu.2⟩
          exact Nat.le_trans hsub (hdegR v hvV)
        dsimp only [US] at h1 h2 h3
        omega
      rw [← hsum_part]
      rw [Nat.add_mul]
      omega
    have hlt : (r - 1) * Δ < (S_comp.length + (bipNbr E S V).length) * Δ := by omega
    have hcard : r - 1 < S_comp.length + (bipNbr E S V).length := by
      cases Nat.lt_or_ge (r - 1) (S_comp.length + (bipNbr E S V).length) with
      | inl h => exact h
      | inr h =>
        have hmul : (S_comp.length + (bipNbr E S V).length) * Δ ≤ (r - 1) * Δ :=
          Nat.mul_le_mul_right Δ h
        omega
    omega
  have hdef := hall_deficiency E U V (U.length - r) hU hV (Nat.sub_le _ _) hHall
  rcases hdef with ⟨M, hlen, h1, h2, hmem⟩
  exact ⟨M, by omega, h1, h2, hmem⟩

/-- Minimum-degree König matching when `d_min = r - 1`: `|U| * (r - 1) < |E|` suffices. -/
theorem bipartite_matching_of_mindeg_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) (U : List α) (V : List β) (r : Nat)
    (hU : U.Nodup) (hV : V.Nodup) (hr : 1 ≤ r) (hrU : r ≤ U.length)
    (hdegMin : ∀ u ∈ U, r - 1 ≤ (V.filter fun v => E u v).length)
    (hE0 : U.length * (r - 1) < (U.map fun u => (V.filter fun v => E u v).length).sum) :
    ∃ M : List (α × β),
      M.length ≥ r ∧
      (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧
      (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V ∧ E p.1 p.2 = true) := by
  have hHall : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ U) →
      S.length ≤ (bipNbr E S V).length + (U.length - r) := by
    intro S _ hSsub
    by_cases hSne : S = []
    · subst hSne; simp
    · rcases List.exists_mem_of_ne_nil S hSne with ⟨u₀, hu₀⟩
      have hdeg_u0 : r - 1 ≤ (V.filter fun v => E u₀ v).length := hdegMin u₀ (hSsub u₀ hu₀)
      have hsub_nbr : (V.filter fun v => E u₀ v).length ≤ (bipNbr E S V).length := by
        apply length_le_of_nodup_subset _ _ (hV.filter _)
        intro y hy
        rw [List.mem_filter] at hy
        exact (mem_bipNbr E S V y).mpr ⟨hy.1, u₀, hu₀, hy.2⟩
      by_cases hfull : S.length = U.length
      · apply Classical.byContradiction
        intro hno
        have hlt : (bipNbr E S V).length + (U.length - r) < S.length := by omega
        have hbn_le : (bipNbr E S V).length ≤ r - 1 := by
          have : S.length ≤ U.length := length_le_of_nodup_subset S U ‹_› hSsub
          omega
        have hall_U : ∀ u ∈ U, (V.filter fun v => E u v).length ≤ (bipNbr E S V).length := by
          intro u hu
          have huS : u ∈ S := by
            apply Classical.byContradiction
            intro hnu
            have hle := length_le_of_nodup_subset S (U.erase u) ‹_› (fun x hx =>
              mem_erase_of_ne (hSsub x hx) (fun heq => hnu (heq ▸ hx)))
            have her := length_erase_of_mem hu
            omega
          apply length_le_of_nodup_subset _ _ (hV.filter _)
          intro y hy
          rw [List.mem_filter] at hy
          exact (mem_bipNbr E S V y).mpr ⟨hy.1, u, huS, hy.2⟩
        have hsum_le : (U.map fun u => (V.filter fun v => E u v).length).sum ≤ U.length * (r - 1) := by
          apply sum_map_le_const
          intro u hu
          have := hall_U u hu
          omega
        omega
      · have hbn : r - 1 ≤ (bipNbr E S V).length := Nat.le_trans hdeg_u0 hsub_nbr
        have hSle : S.length ≤ U.length := length_le_of_nodup_subset S U ‹_› hSsub
        omega
  have hdef := hall_deficiency E U V (U.length - r) hU hV (Nat.sub_le _ _) hHall
  rcases hdef with ⟨M, hlen, h1, h2, hmem⟩
  exact ⟨M, by omega, h1, h2, hmem⟩

/-- Minimum-degree König bipartite matching:
    If `d_min ≤ deg_E(u) ≤ D_L` for all `u ∈ U`, with `d_min < r - 1`, `α = r - 1 - d_min`,
    and `|E| > max(|U|*(r - 1), α*D_L + (|U| - α)*d_min)`, then a matching of size `≥ r` exists. -/
theorem bipartite_matching_of_mindeg_edge_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) (U : List α) (V : List β) (r d_min D_L : Nat)
    (hU : U.Nodup) (hV : V.Nodup) (hrU : r ≤ U.length) (hd_lt : d_min < r - 1)
    (hdegMin : ∀ u ∈ U, d_min ≤ (V.filter fun v => E u v).length)
    (hdegMax : ∀ u ∈ U, (V.filter fun v => E u v).length ≤ D_L)
    (hE0 : U.length * (r - 1) < (U.map fun u => (V.filter fun v => E u v).length).sum)
    (hE1 : (r - 1 - d_min) * D_L + (U.length - (r - 1 - d_min)) * d_min <
           (U.map fun u => (V.filter fun v => E u v).length).sum) :
    ∃ M : List (α × β),
      M.length ≥ r ∧
      (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧
      (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V ∧ E p.1 p.2 = true) := by
  let alp := r - 1 - d_min
  have halp_pos : 0 < alp := by dsimp only [alp]; omega
  have halp_lt : alp < U.length := by dsimp only [alp]; omega
  have hHall : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ U) →
      S.length ≤ (bipNbr E S V).length + (U.length - r) := by
    intro S hSnd hSsub
    apply Classical.byContradiction
    intro hno
    have hSne : S ≠ [] := fun h => by subst h; simp at hno
    rcases List.exists_mem_of_ne_nil S hSne with ⟨u₀, hu₀⟩
    have hb_ge : d_min ≤ (bipNbr E S V).length := by
      have h1 := hdegMin u₀ (hSsub u₀ hu₀)
      have h2 : (V.filter fun v => E u₀ v).length ≤ (bipNbr E S V).length := by
        apply length_le_of_nodup_subset _ _ (hV.filter _)
        intro y hy
        rw [List.mem_filter] at hy
        exact (mem_bipNbr E S V y).mpr ⟨hy.1, u₀, hu₀, hy.2⟩
      omega
    let S_comp := U.filter fun x => !(x ∈ S)
    have hS_split : S.length + S_comp.length = U.length := by
      have hpart := filter_add_filter_not U (fun x => decide (x ∈ S))
      have heq1 : (U.filter fun x => decide (x ∈ S)).length = S.length := by
        have h1 : (U.filter fun x => decide (x ∈ S)).length ≤ S.length :=
          length_le_of_nodup_subset _ _ (hU.filter _) (fun x hx => by
            have := (List.mem_filter.mp hx).2; simp at this; exact this)
        have h2 : S.length ≤ (U.filter fun x => decide (x ∈ S)).length :=
          length_le_of_nodup_subset _ _ hSnd (fun x hx => List.mem_filter.mpr ⟨hSsub x hx, by simp [hx]⟩)
        omega
      have heq2 : S_comp.length = (U.filter fun x => !(decide (x ∈ S))).length :=
        filter_length_congr U _ _ (fun x _ => by simp)
      omega
    let a := S_comp.length
    let b := (bipNbr E S V).length
    have hab_le : a + b ≤ r - 1 := by dsimp only [a, b]; omega
    have ha_le : a ≤ alp := by dsimp only [alp]; omega
    have hE_upper : (U.map fun u => (V.filter fun v => E u v).length).sum ≤
        a * D_L + (r - 1 - a) * (U.length - a) := by
      have hsum_part := filter_sum_partition U (fun x => decide (x ∈ S))
        (fun u => (V.filter fun v => E u v).length)
      have hcomp_le : ((U.filter fun x => !(decide (x ∈ S))).map
          fun u => (V.filter fun v => E u v).length).sum ≤ a * D_L := by
        have hlen_c : (U.filter fun x => !(decide (x ∈ S))).length = a :=
          filter_length_congr U _ _ (fun x _ => by simp)
        rw [← hlen_c]
        exact sum_map_le_const _ _ D_L (fun u hu => hdegMax u (List.mem_filter.mp hu).1)
      have hS_le : ((U.filter fun x => decide (x ∈ S)).map
          fun u => (V.filter fun v => E u v).length).sum ≤ (r - 1 - a) * (U.length - a) := by
        have hUS_len : (U.filter fun x => decide (x ∈ S)).length = U.length - a := by
          have hpart := filter_add_filter_not U (fun x => decide (x ∈ S))
          have heq2 : a = (U.filter fun x => !(decide (x ∈ S))).length :=
            filter_length_congr U _ _ (fun x _ => by simp)
          omega
        have h1 : ((U.filter fun x => decide (x ∈ S)).map
            fun u => (V.filter fun v => E u v).length).sum ≤ (U.filter fun x => decide (x ∈ S)).length * b := by
          apply sum_map_le_const
          intro u hu
          have huS : u ∈ S := by
            have := (List.mem_filter.mp hu).2; simp at this; exact this
          apply length_le_of_nodup_subset _ _ (hV.filter _)
          intro y hy
          rw [List.mem_filter] at hy
          exact (mem_bipNbr E S V y).mpr ⟨hy.1, u, huS, hy.2⟩
        rw [hUS_len] at h1
        have h2 : (U.length - a) * b ≤ (U.length - a) * (r - 1 - a) :=
          Nat.mul_le_mul_left _ (by omega)
        have hc : (U.length - a) * (r - 1 - a) = (r - 1 - a) * (U.length - a) := Nat.mul_comm _ _
        omega
      rw [← hsum_part]; omega
    let E_tot := (U.map fun u => (V.filter fun v => E u v).length).sum
    let g0 := U.length * (r - 1)
    let g1 := alp * D_L + (U.length - alp) * d_min
    have hconv : alp * (a * D_L + (r - 1 - a) * (U.length - a)) + alp * a * (alp - a) =
        (alp - a) * g0 + a * g1 := by
      let rma := r - 1 - a
      have hrma : rma = d_min + (alp - a) := by dsimp only [rma, alp]; omega
      let Uma := U.length - a
      let Umalp := U.length - alp
      have hUmalp : Umalp + alp = U.length := by dsimp only [Umalp]; omega
      let am := alp - a
      have ham : a + am = alp := by dsimp only [am]; omega
      have hUma_eq : Uma = Umalp + am := by dsimp only [Uma, Umalp, am]; omega
      have hrm1 : r - 1 = d_min + alp := by dsimp only [alp]; omega
      dsimp only [g0, g1]
      change alp * (a * D_L + rma * Uma) + alp * a * am = am * (U.length * (r - 1)) + a * (alp * D_L + Umalp * d_min)
      rw [hrma, hrm1, ← hUmalp, hUma_eq, ← ham]
      grind
    have hlt_lhs : alp * E_tot ≤ alp * (a * D_L + (r - 1 - a) * (U.length - a)) :=
      Nat.mul_le_mul_left alp hE_upper
    have hlt_rhs : (alp - a) * g0 + a * g1 < alp * E_tot := by
      have h1 : (alp - a) * g0 ≤ (alp - a) * E_tot := Nat.mul_le_mul_left _ (Nat.le_of_lt hE0)
      have h2 : a * g1 ≤ a * E_tot := Nat.mul_le_mul_left _ (Nat.le_of_lt hE1)
      by_cases ha0 : a = 0
      · rw [ha0]
        simp only [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
        exact Nat.mul_lt_mul_of_pos_left hE0 halp_pos
      · have hposa : 0 < a := Nat.pos_of_ne_zero ha0
        have h2s : a * g1 < a * E_tot := Nat.mul_lt_mul_of_pos_left hE1 hposa
        have hsum_e : (alp - a) * E_tot + a * E_tot = alp * E_tot := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha_le]
        omega
    omega
  have hdef := hall_deficiency E U V (U.length - r) hU hV (Nat.sub_le _ _) hHall
  rcases hdef with ⟨M, hlen, h1, h2, hmem⟩
  exact ⟨M, by omega, h1, h2, hmem⟩

/-- Greedily extend an existing matching `M₀` across `S_touch` whenever every `u ∈ S_touch` has
    `deg_E(u, V) ≥ |M₀| + |S_touch|`. -/
theorem extend_matching_greedy_last {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) (S_touch : List α) (V : List β) :
    ∀ (M₀ : List (α × β)),
      (M₀.map Prod.fst).Nodup → (M₀.map Prod.snd).Nodup →
      S_touch.Nodup → V.Nodup →
      (∀ u ∈ S_touch, u ∉ M₀.map Prod.fst) →
      (∀ u ∈ S_touch, M₀.length + S_touch.length ≤ (V.filter fun y => E u y).length) →
      (∀ p ∈ M₀, p.2 ∈ V) →
      ∃ M : List (α × β),
        M.length = M₀.length + S_touch.length ∧
        (M.map Prod.fst).Nodup ∧
        (M.map Prod.snd).Nodup ∧
        (∀ p ∈ M, p ∈ M₀ ∨ (p.1 ∈ S_touch ∧ p.2 ∈ V ∧ E p.1 p.2 = true)) := by
  induction S_touch with
  | nil =>
    intro M₀ h1 h2 _ _ _ _ _
    exact ⟨M₀, by simp, h1, h2, fun _ hp => Or.inl hp⟩
  | cons u us ih =>
    intro M₀ hM1 hM2 hSt hV hdisj hdeg hMmem
    have hSt' := List.nodup_cons.mp hSt
    have hdeg_u := hdeg u List.mem_cons_self
    simp only [List.length_cons] at hdeg_u
    let used := M₀.map Prod.snd
    let nbrs := V.filter fun y => E u y
    let cand := nbrs.filter fun y => !(y ∈ used)
    have hpart := filter_add_filter_not nbrs (fun y => decide (y ∈ used))
    have hused_le : (nbrs.filter fun y => decide (y ∈ used)).length ≤ M₀.length := by
      calc (nbrs.filter fun y => decide (y ∈ used)).length
          ≤ used.length := length_le_of_nodup_subset _ _ ((hV.filter _).filter _) (fun y hy => by
            have := (List.mem_filter.mp hy).2; simp at this; exact this)
        _ = M₀.length := by simp [used]
    have hcand_eq : cand.length = (nbrs.filter fun y => !(decide (y ∈ used))).length :=
      filter_length_congr nbrs _ _ (fun y _ => by simp)
    have hdeg_nbrs : M₀.length + (us.length + 1) ≤ nbrs.length := hdeg_u
    have hcand_pos : 1 ≤ cand.length := by omega
    have hcand_ne : cand ≠ [] := fun h => by rw [h] at hcand_pos; simp at hcand_pos
    rcases List.exists_mem_of_ne_nil cand hcand_ne with ⟨y, hy⟩
    have hy' := List.mem_filter.mp hy
    have hy_nbr := List.mem_filter.mp hy'.1
    have hy_nused : y ∉ used := by
      have := hy'.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this; exact this
    have hu_nM0 : u ∉ M₀.map Prod.fst := hdisj u List.mem_cons_self
    have hM1' : (((u, y) :: M₀).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hu_nM0, hM1⟩
    have hM2' : (((u, y) :: M₀).map Prod.snd).Nodup := List.nodup_cons.mpr ⟨hy_nused, hM2⟩
    have hdisj' : ∀ w ∈ us, w ∉ ((u, y) :: M₀).map Prod.fst := fun w hw hm => by
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | hmw
      · exact hSt'.1 hw
      · exact hdisj w (List.mem_cons_of_mem _ hw) hmw
    have hdeg' : ∀ w ∈ us, ((u, y) :: M₀).length + us.length ≤ (V.filter fun z => E w z).length := by
      intro w hw
      have := hdeg w (List.mem_cons_of_mem _ hw)
      simp only [List.length_cons] at this ⊢
      omega
    have hMmem' : ∀ p ∈ (u, y) :: M₀, p.2 ∈ V := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hpM0
      · exact hy_nbr.1
      · exact hMmem p hpM0
    rcases ih ((u, y) :: M₀) hM1' hM2' hSt'.2 hV hdisj' hdeg' hMmem' with
      ⟨M, hMlen, h1, h2, hMprop⟩
    refine ⟨M, by simp only [List.length_cons] at hMlen ⊢; omega, h1, h2, fun p hp => ?_⟩
    rcases hMprop p hp with hp1 | ⟨hp1, hp2, hp3⟩
    · rcases List.mem_cons.mp hp1 with rfl | hpM0
      · exact Or.inr ⟨List.mem_cons_self, hy_nbr.1, hy_nbr.2⟩
      · exact Or.inl hpM0
    · exact Or.inr ⟨List.mem_cons_of_mem _ hp1, hp2, hp3⟩

/-- Degree-2 binomial lower bound: for `m ≥ 2`, `2 * (X + A)^m ≥ 2*X^m + 2*m*X^(m-1)*A + m*(m-1)*X^(m-2)*A^2`. -/
theorem pow_add_ge_deg2 (X A : Nat) :
    ∀ m : Nat, 2 ≤ m →
      2 * X ^ m + 2 * m * X ^ (m - 1) * A + m * (m - 1) * X ^ (m - 2) * A * A ≤
      2 * (X + A) ^ m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by grind
  | m + 3, _ => by
    have ih := pow_add_ge_deg2 X A (m + 2) (by omega)
    have hmul := Nat.mul_le_mul_left (X + A) ih
    have hm1 : m + 3 - 1 = m + 2 := rfl
    have hm2 : m + 3 - 2 = m + 1 := rfl
    have hm1' : m + 2 - 1 = m + 1 := rfl
    have hm2' : m + 2 - 2 = m := rfl
    rw [hm1', hm2'] at hmul
    rw [hm1, hm2]
    have hLHS : (X + A) * (2 * X ^ (m + 2) + 2 * (m + 2) * X ^ (m + 1) * A + (m + 2) * (m + 1) * X ^ m * A * A) =
        2 * X ^ (m + 3) + 2 * (m + 3) * X ^ (m + 2) * A + (m + 3) * (m + 2) * X ^ (m + 1) * A * A +
        (m + 2) * (m + 1) * X ^ m * A * A * A := by
      have hp1 : X ^ (m + 3) = X * X ^ (m + 2) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      have hp2 : X ^ (m + 2) = X * X ^ (m + 1) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      have hp3 : X ^ (m + 1) = X * X ^ m := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      rw [hp1, hp2, hp3]
      grind
    have hRHS : (X + A) * (2 * (X + A) ^ (m + 2)) = 2 * (X + A) ^ (m + 3) := by
      have hp : (X + A) ^ (m + 3) = (X + A) * (X + A) ^ (m + 2) := by
        rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      rw [hp]; grind
    omega

/-- Decoupled degree-2 amplification: `9 * (X + A) ≤ 5 * m * A` (`m ≥ 1`) implies `3 * X^m ≤ (X + A)^m`. -/
theorem amp_deg2_of_9_5 (X A m : Nat) (hm : 1 ≤ m) (h95 : 9 * (X + A) ≤ 5 * m * A) :
    3 * X ^ m ≤ (X + A) ^ m := by
  by_cases hm1 : m = 1
  · subst hm1
    have hX0 : X = 0 := by omega
    subst hX0; simp
  · have hm2 : 2 ≤ m := by omega
    have hbin := pow_add_ge_deg2 X A m hm2
    have h5m : 9 * X ≤ 5 * m * A := by omega
    have h5m2 : 81 * X * X ≤ 25 * m * m * A * A := by
      have h := Nat.mul_le_mul h5m h5m
      have hl : 9 * X * (9 * X) = 81 * X * X := by grind
      have hr : 5 * m * A * (5 * m * A) = 25 * m * m * A * A := by grind
      omega
    have hscaled : 25 * m * (2 * X ^ m + 2 * m * X ^ (m - 1) * A + m * (m - 1) * X ^ (m - 2) * A * A) ≤
        25 * m * (2 * (X + A) ^ m) := Nat.mul_le_mul_left _ hbin
    have hm1eq : X * X ^ (m - 1) = X ^ m := by
      have hme : (m - 1) + 1 = m := by omega
      calc X * X ^ (m - 1) = X ^ (m - 1) * X := Nat.mul_comm _ _
        _ = X ^ ((m - 1) + 1) := (Nat.pow_succ X (m - 1)).symm
        _ = X ^ m := by rw [hme]
    have hm2eq : X * X * X ^ (m - 2) = X ^ m := by
      have hme : (m - 2) + 2 = m := by omega
      calc X * X * X ^ (m - 2) = X * (X * X ^ (m - 2)) := Nat.mul_assoc _ _ _
        _ = X * (X ^ (m - 2) * X) := by rw [Nat.mul_comm X (X ^ (m - 2))]
        _ = X * X ^ ((m - 2) + 1) := by rw [← Nat.pow_succ X (m - 2)]
        _ = X ^ ((m - 2) + 1) * X := Nat.mul_comm _ _
        _ = X ^ ((m - 2) + 2) := (Nat.pow_succ X ((m - 2) + 1)).symm
        _ = X ^ m := by rw [hme]
    have ht2 : 90 * m * X ^ m ≤ 25 * m * (2 * m * X ^ (m - 1) * A) := by
      have h := Nat.mul_le_mul_left (10 * m) (Nat.mul_le_mul_right (X ^ (m - 1)) h5m)
      have hl : 10 * m * (9 * X * X ^ (m - 1)) = 90 * m * (X * X ^ (m - 1)) := by grind
      have hr : 10 * m * (5 * m * A * X ^ (m - 1)) = 25 * m * (2 * m * X ^ (m - 1) * A) := by grind
      rw [hm1eq] at hl; omega
    have ht3 : 81 * (m - 1) * X ^ m ≤ 25 * m * (m * (m - 1) * X ^ (m - 2) * A * A) := by
      have h := Nat.mul_le_mul_left (m - 1) (Nat.mul_le_mul_right (X ^ (m - 2)) h5m2)
      have hl : (m - 1) * (81 * X * X * X ^ (m - 2)) = 81 * (m - 1) * (X * X * X ^ (m - 2)) := by grind
      have hr : (m - 1) * (25 * m * m * A * A * X ^ (m - 2)) = 25 * m * (m * (m - 1) * X ^ (m - 2) * A * A) := by grind
      rw [hm2eq] at hl; omega
    have hfin : 50 * m * (3 * X ^ m) ≤ 50 * m * ((X + A) ^ m) := by
      have hl1 : 50 * m * (3 * X ^ m) + (71 * m - 81) * X ^ m =
          (50 * m + 90 * m + 81 * (m - 1)) * X ^ m := by
        have hlin : 50 * m * 3 + (71 * m - 81) = 50 * m + 90 * m + 81 * (m - 1) := by omega
        calc 50 * m * (3 * X ^ m) + (71 * m - 81) * X ^ m
            = (50 * m * 3 + (71 * m - 81)) * X ^ m := by grind
          _ = (50 * m + 90 * m + 81 * (m - 1)) * X ^ m := by rw [hlin]
      have hcomb : (50 * m + 90 * m + 81 * (m - 1)) * X ^ m ≤ 25 * m * (2 * (X + A) ^ m) := by
        have hx : (50 * m + 90 * m + 81 * (m - 1)) * X ^ m =
            25 * m * (2 * X ^ m) + 90 * m * X ^ m + 81 * (m - 1) * X ^ m := by grind
        have hdist : 25 * m * (2 * X ^ m + 2 * m * X ^ (m - 1) * A + m * (m - 1) * X ^ (m - 2) * A * A) =
            25 * m * (2 * X ^ m) + 25 * m * (2 * m * X ^ (m - 1) * A) +
            25 * m * (m * (m - 1) * X ^ (m - 2) * A * A) := by
          simp only [Nat.mul_add]
        omega
      have hr : 25 * m * (2 * (X + A) ^ m) = 50 * m * ((X + A) ^ m) := by grind
      omega
    exact Nat.le_of_mul_le_mul_left hfin (by omega)

private def winTailSum (δ : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, m + 1 => δ a + winTailSum δ (a + 1) m

private theorem range_sum_eq_winTailSum (δ : Nat → Nat) :
    ∀ (j a : Nat), ((List.range j).map fun i => δ (a + i)).sum = winTailSum δ a j
  | 0, _ => by simp [winTailSum]
  | j + 1, a => by
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
    simp only [Nat.add_zero, winTailSum]
    have hshift : ((List.map Nat.succ (List.range j)).map fun i => δ (a + i)).sum =
        ((List.range j).map fun i => δ ((a + 1) + i)).sum := by
      rw [List.map_map]
      congr 1; apply List.map_congr_left; intro i _
      have hidx : a + Nat.succ i = (a + 1) + i := by omega
      simp only [Function.comp, hidx]
    rw [hshift, range_sum_eq_winTailSum δ j (a + 1)]

private theorem winTailSum_mono (δ : Nat → Nat) (a : Nat) :
    ∀ k j : Nat, k ≤ j → winTailSum δ a k ≤ winTailSum δ a j := by
  intro k
  induction k generalizing a with
  | zero => intro j _; simp [winTailSum]
  | succ k ih =>
    intro j hk
    cases j with
    | zero => omega
    | succ j =>
      simp only [winTailSum]
      have := ih (a + 1) j (by omega)
      omega

/-- Discrete exponential window blowup by telescoping tail-sum induction. -/
theorem window_exp_blowup (δ : Nat → Nat) (d j m_step A B_tot C_co U_gap : Nat)
    (hmd : m_step ≤ d) (hmj : m_step ≤ j - 1) (hj2 : 2 ≤ j) (hAC : A ≤ C_co)
    (hstep : ∀ a ≤ d, A * ((List.range j).map fun i => δ (a + i)).sum + B_tot ≤ C_co * δ a)
    (hU : ∀ i ≤ d + j - 1, δ i ≤ U_gap) :
    C_co ^ m_step * B_tot ≤ (C_co - A) ^ (m_step + 1) * U_gap := by
  let X := C_co - A
  have hCXA : C_co = X + A := by dsimp only [X]; omega
  let P : Nat → Nat := fun k => winTailSum δ (d + 1 - k) k
  have hP0 : P 0 = 0 := rfl
  have hP_step : ∀ k, k ≤ d → P (k + 1) = δ (d - k) + P k := by
    intro k hk
    dsimp only [P]
    have heq : d + 1 - (k + 1) = d - k := by omega
    have heq2 : d - k + 1 = d + 1 - k := by omega
    rw [heq]
    simp only [winTailSum, heq2]
  have hwin : ∀ k, k ≤ d → k ≤ j - 1 → A * P k + B_tot ≤ X * δ (d - k) := by
    intro k hk hkj
    have hst := hstep (d - k) (by omega)
    rw [range_sum_eq_winTailSum] at hst
    have h1 : winTailSum δ (d - k) (k + 1) ≤ winTailSum δ (d - k) j :=
      winTailSum_mono δ (d - k) (k + 1) j (by omega)
    have h2 : winTailSum δ (d - k) (k + 1) = δ (d - k) + P k := by
      rw [← hP_step k hk]; dsimp only [P]; congr 1; omega
    have h12 : A * (δ (d - k) + P k) ≤ A * winTailSum δ (d - k) j := by
      rw [← h2]; exact Nat.mul_le_mul_left A h1
    have h3 : A * (δ (d - k) + P k) + B_tot ≤ C_co * δ (d - k) := by omega
    rw [hCXA, Nat.add_mul, Nat.mul_add] at h3
    omega
  have hind : ∀ k, k ≤ m_step → C_co ^ k * B_tot ≤ X ^ k * (A * P k + B_tot) := by
    intro k
    induction k with
    | zero => intro _; simp [hP0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hw := hwin k (by omega) (by omega)
      have hmul : C_co ^ (k + 1) * B_tot = C_co * (C_co ^ k * B_tot) := by
        rw [Nat.pow_succ, Nat.mul_comm (C_co ^ k) C_co, Nat.mul_assoc]
      rw [hmul]
      have h1 : C_co * (C_co ^ k * B_tot) ≤ (X + A) * (X ^ k * (A * P k + B_tot)) := by
        rw [← hCXA]; exact Nat.mul_le_mul_left C_co ih'
      have h2 : A * (A * P k + B_tot) ≤ A * (X * δ (d - k)) :=
        Nat.mul_le_mul_left A hw
      have h3 : A * X ^ k * (A * P k + B_tot) ≤ A * X ^ k * (X * δ (d - k)) :=
        Nat.mul_le_mul_left (A * X ^ k) hw
      have hxp : X ^ (k + 1) = X * X ^ k := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      have hexp1 : (X + A) * (X ^ k * (A * P k + B_tot)) =
          X ^ (k + 1) * (A * P k + B_tot) + A * X ^ k * (A * P k + B_tot) := by
        rw [hxp]; grind
      have hexp2 : X ^ (k + 1) * (A * P k + B_tot) + A * X ^ k * (X * δ (d - k)) =
          X ^ (k + 1) * (A * (δ (d - k) + P k) + B_tot) := by
        rw [hxp]; grind
      rw [hP_step k (by omega)]
      omega
  have hlast := hind m_step (Nat.le_refl m_step)
  have hw_last := hwin m_step hmd hmj
  have hmul : X ^ m_step * (A * P m_step + B_tot) ≤ X ^ m_step * (X * δ (d - m_step)) :=
    Nat.mul_le_mul_left _ hw_last
  have hdu : δ (d - m_step) ≤ U_gap := hU (d - m_step) (by omega)
  have hmul2 : X ^ m_step * (X * δ (d - m_step)) ≤ X ^ (m_step + 1) * U_gap := by
    have hxp : X ^ (m_step + 1) = X ^ m_step * X := Nat.pow_succ X m_step
    rw [hxp, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left X hdu)
  exact Nat.le_trans hlast (Nat.le_trans hmul hmul2)

/-- Pure-`Nat` endpoint certification for `C2 * x^2 + C0 < C1 * x` on `[L / D, R]`. -/
theorem concave_quad_nat_lt (D x L R C2 C1 C0 : Nat)
    (hD : 0 < D) (hL : L ≤ D * x) (hxR : x ≤ R)
    (hLeft : C2 * L * L + D * D * C0 < D * C1 * L)
    (hRight : C2 * R * R + C0 < C1 * R) :
    C2 * x * x + C0 < C1 * x := by
  let u := D * x - L
  let v := D * R - D * x
  have hu : L + u = D * x := by dsimp only [u]; omega
  have hv : D * x + v = D * R := by
    have : D * x ≤ D * R := Nat.mul_le_mul_left D hxR
    dsimp only [v]; omega
  let PL := D * C1 * L - (C2 * L * L + D * D * C0)
  let PR := C1 * R - (C2 * R * R + C0)
  have hPL_pos : 0 < PL := by dsimp only [PL]; omega
  have hPR_pos : 0 < PR := by dsimp only [PR]; omega
  have hPL_eq : C2 * L * L + D * D * C0 + PL = D * C1 * L := by dsimp only [PL]; omega
  have hPR_eq : C2 * R * R + C0 + PR = C1 * R := by dsimp only [PR]; omega
  by_cases huv0 : u + v = 0
  · have hu0 : u = 0 := by omega
    have hDxL : D * x = L := by omega
    have hDx_pos : 0 < D * D := Nat.mul_pos hD hD
    have heqL : D * D * (C2 * x * x + C0) + PL = D * D * (C1 * x) := by
      have h1 : D * D * (C2 * x * x) = C2 * (D * x) * (D * x) := by grind
      have h2 : D * D * (C1 * x) = D * C1 * (D * x) := by grind
      rw [Nat.mul_add, h1, h2, hDxL]
      exact hPL_eq
    have hmul : D * D * (C2 * x * x + C0) < D * D * (C1 * x) := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have huv_pos : 0 < u + v := by omega
    have hpos_coef : 0 < (u + v) * (D * D) := Nat.mul_pos huv_pos (Nat.mul_pos hD hD)
    have hid : (u + v) * (D * D) * (C1 * x) =
        (u + v) * (D * D) * (C2 * x * x + C0) + v * PL + u * (D * D) * PR + C2 * u * v * (u + v) := by
      have hL_mul : D * C1 * L = C2 * L * L + D * D * C0 + PL := hPL_eq.symm
      have hR_mul : C1 * R = C2 * R * R + C0 + PR := hPR_eq.symm
      grind
    have hstrict : 0 < v * PL + u * (D * D) * PR := by
      by_cases hv0 : v = 0
      · have hu_pos : 0 < u := by omega
        have h1 : 0 < u * (D * D) * PR := Nat.mul_pos (Nat.mul_pos hu_pos (Nat.mul_pos hD hD)) hPR_pos
        omega
      · have hv_pos : 0 < v := by omega
        have h1 : 0 < v * PL := Nat.mul_pos hv_pos hPL_pos
        omega
    have hmul : (u + v) * (D * D) * (C2 * x * x + C0) < (u + v) * (D * D) * (C1 * x) := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Pure-`Nat` endpoint certification for `C2 * x^2 + C0 ≤ C1 * x` on `[L / D, R]`. -/
theorem concave_quad_nat_le (D x L R C2 C1 C0 : Nat)
    (hD : 0 < D) (hL : L ≤ D * x) (hxR : x ≤ R)
    (hLeft : C2 * L * L + D * D * C0 ≤ D * C1 * L)
    (hRight : C2 * R * R + C0 ≤ C1 * R) :
    C2 * x * x + C0 ≤ C1 * x := by
  let u := D * x - L
  let v := D * R - D * x
  have hu : L + u = D * x := by dsimp only [u]; omega
  have hv : D * x + v = D * R := by
    have : D * x ≤ D * R := Nat.mul_le_mul_left D hxR
    dsimp only [v]; omega
  let PL := D * C1 * L - (C2 * L * L + D * D * C0)
  let PR := C1 * R - (C2 * R * R + C0)
  have hPL_eq : C2 * L * L + D * D * C0 + PL = D * C1 * L := by dsimp only [PL]; omega
  have hPR_eq : C2 * R * R + C0 + PR = C1 * R := by dsimp only [PR]; omega
  by_cases huv0 : u + v = 0
  · have hu0 : u = 0 := by omega
    have hDxL : D * x = L := by omega
    have heqL : D * D * (C2 * x * x + C0) + PL = D * D * (C1 * x) := by
      have h1 : D * D * (C2 * x * x) = C2 * (D * x) * (D * x) := by grind
      have h2 : D * D * (C1 * x) = D * C1 * (D * x) := by grind
      rw [Nat.mul_add, h1, h2, hDxL]
      exact hPL_eq
    have hmul : D * D * (C2 * x * x + C0) ≤ D * D * (C1 * x) := by omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hD hD)
  · have hpos_coef : 0 < (u + v) * (D * D) := Nat.mul_pos (by omega) (Nat.mul_pos hD hD)
    have hid : (u + v) * (D * D) * (C1 * x) =
        (u + v) * (D * D) * (C2 * x * x + C0) + v * PL + u * (D * D) * PR + C2 * u * v * (u + v) := by
      grind
    have hmul : (u + v) * (D * D) * (C2 * x * x + C0) ≤ (u + v) * (D * D) * (C1 * x) := by omega
    exact Nat.le_of_mul_le_mul_left hmul hpos_coef

/-! ### Section 2b: Ordered `k`-Tuples and Uniform Pair Averaging -/

def kTuples {α : Type} [DecidableEq α] (V : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => V.flatMap fun x => (kTuples (V.erase x) k).map (x :: ·)

theorem sum_map_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → Nat) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem length_flatMap_eq_sum {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map fun x => (f x).length).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

theorem mem_kTuples_props {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (V : List α), V.Nodup →
      ∀ L ∈ kTuples V k, L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ V)
  | 0, V, _, L, hL => by
    simp [kTuples] at hL
    subst hL
    exact ⟨rfl, List.nodup_nil, fun _ h => by cases h⟩
  | k + 1, V, hV, L, hL => by
    simp only [kTuples, List.mem_flatMap, List.mem_map] at hL
    rcases hL with ⟨x, hxV, L', hL', rfl⟩
    have ih := mem_kTuples_props k (V.erase x) (hV.erase x) L' hL'
    refine ⟨by simp [ih.1], ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, ih.2.1⟩
      intro hxL'
      exact notMem_erase_of_nodup hV (ih.2.2 x hxL')
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyL'
      · exact hxV
      · exact List.mem_of_mem_erase (ih.2.2 y hyL')

theorem kTuples_length_const {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (V W : List α), V.Nodup → W.Nodup → V.length = W.length →
      (kTuples V k).length = (kTuples W k).length
  | 0, _, _, _, _, _ => by simp [kTuples]
  | k + 1, V, W, hV, hW, hlen => by
    cases W with
    | nil =>
      have : V = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst this; rfl
    | cons w₀ ws =>
      have hlen' : ∀ x ∈ V, (kTuples (V.erase x) k).length = (kTuples (ws) k).length := by
        intro x hxV
        apply kTuples_length_const k (V.erase x) ws (hV.erase x) (List.nodup_cons.mp hW).2
        have hx := length_erase_of_mem hxV
        simp only [List.length_cons] at hlen
        omega
      have hlenW : ∀ y ∈ w₀ :: ws, (kTuples ((w₀ :: ws).erase y) k).length = (kTuples ws k).length := by
        intro y hyW
        apply kTuples_length_const k ((w₀ :: ws).erase y) ws (hW.erase y) (List.nodup_cons.mp hW).2
        have hy := length_erase_of_mem hyW
        simp only [List.length_cons] at hy ⊢
        omega
      simp only [kTuples, length_flatMap_eq_sum]
      have h1 : (V.map fun x => ((kTuples (V.erase x) k).map (x :: ·)).length).sum =
          V.length * (kTuples ws k).length := by
        calc (V.map fun x => ((kTuples (V.erase x) k).map (x :: ·)).length).sum
            = (V.map fun _ => (kTuples ws k).length).sum := by
              congr 1; apply List.map_congr_left; intro x hx; rw [List.length_map]; exact hlen' x hx
          _ = V.length * (kTuples ws k).length := sum_map_const V _
      have h2 : ((w₀ :: ws).map fun y => ((kTuples ((w₀ :: ws).erase y) k).map (y :: ·)).length).sum =
          (w₀ :: ws).length * (kTuples ws k).length := by
        calc ((w₀ :: ws).map fun y => ((kTuples ((w₀ :: ws).erase y) k).map (y :: ·)).length).sum
            = ((w₀ :: ws).map fun _ => (kTuples ws k).length).sum := by
              congr 1; apply List.map_congr_left; intro y hy; rw [List.length_map]; exact hlenW y hy
          _ = (w₀ :: ws).length * (kTuples ws k).length := sum_map_const _ _
      rw [h1, h2, hlen]

theorem kTuples_length_step {α : Type} [DecidableEq α] (k : Nat) (V : List α)
    (hV : V.Nodup) {x₀ : α} (hx₀ : x₀ ∈ V) :
    (kTuples V (k + 1)).length = V.length * (kTuples (V.erase x₀) k).length := by
  simp only [kTuples, length_flatMap_eq_sum]
  calc (V.map fun x => ((kTuples (V.erase x) k).map (x :: ·)).length).sum
      = (V.map fun _ => (kTuples (V.erase x₀) k).length).sum := by
        congr 1; apply List.map_congr_left
        intro x hx
        rw [List.length_map]
        apply kTuples_length_const k _ _ (hV.erase x) (hV.erase x₀)
        have h1 := length_erase_of_mem hx
        have h2 := length_erase_of_mem hx₀
        omega
    _ = V.length * (kTuples (V.erase x₀) k).length := sum_map_const _ _

theorem kTuples_ne_nil {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (V : List α), V.Nodup → k ≤ V.length → kTuples V k ≠ []
  | 0, _, _, _ => by simp [kTuples]
  | k + 1, V, hV, hk => by
    cases V with
    | nil => simp at hk
    | cons x xs =>
      have ih := kTuples_ne_nil k xs (List.nodup_cons.mp hV).2 (by simp at hk; omega)
      intro hnil
      simp only [kTuples] at hnil
      rcases List.exists_mem_of_ne_nil _ ih with ⟨L', hL'⟩
      have hmem : x :: L' ∈ (x :: xs).flatMap fun y => (kTuples ((x :: xs).erase y) k).map (y :: ·) := by
        rw [List.mem_flatMap]
        refine ⟨x, List.mem_cons_self, List.mem_map.mpr ⟨L', ?_, rfl⟩⟩
        have her : (x :: xs).erase x = xs := by simp
        rw [her]
        exact hL'
      rw [hnil] at hmem
      cases hmem

theorem sum_map_erase_eq {α : Type} [DecidableEq α] (V : List α) (hV : V.Nodup) (a : α) (f : α → Nat) :
    ((V.erase a).map f).sum = (V.map fun x => if x = a then 0 else f x).sum := by
  induction V with
  | nil => simp
  | cons z zs ih =>
    have hnd := List.nodup_cons.mp hV
    simp only [List.erase_cons]
    split
    · next hz =>
      simp only [beq_iff_eq] at hz
      subst hz
      simp only [List.map_cons, List.sum_cons, ↓reduceIte, Nat.zero_add]
      symm
      congr 1; apply List.map_congr_left
      intro x hx
      split
      · next hxz => subst hxz; exact absurd hx hnd.1
      · rfl
    · next hz =>
      simp only [beq_iff_eq] at hz
      have hz' : z ≠ a := hz
      simp only [List.map_cons, List.sum_cons, hz', ↓reduceIte]
      rw [ih hnd.2]

theorem sum_map_mul_const {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_hole1_pt {α : Type} [DecidableEq α] (W : List α) (hW : W.Nodup) (b : α) (hb : b ∈ W) (c : Nat) :
    (W.map fun x => if b = x then 0 else c).sum = (W.length - 1) * c := by
  induction W with
  | nil => cases hb
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp hW
    by_cases hby : b = y
    · subst hby
      simp only [List.map_cons, List.sum_cons, ↓reduceIte, Nat.zero_add, List.length_cons]
      have hys : (ys.map fun x => if b = x then 0 else c).sum = ys.length * c := by
        calc (ys.map fun x => if b = x then 0 else c).sum
            = (ys.map fun _ => c).sum := by
              congr 1; apply List.map_congr_left; intro x hx
              have hbx : b ≠ x := fun heq => hnd.1 (heq ▸ hx)
              simp [hbx]
          _ = ys.length * c := sum_map_const _ _
      simpa using hys
    · have hb_ys : b ∈ ys := by
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact absurd rfl hby
        · exact hmem
      have ih' := ih hnd.2 hb_ys
      have hpos : 0 < ys.length := by
        cases ys with
        | nil => cases hb_ys
        | cons _ _ => simp
      simp only [List.map_cons, List.sum_cons, hby, ↓reduceIte, List.length_cons]
      rw [ih']
      cases hyl : ys.length with
      | zero => omega
      | succ m => simp [Nat.succ_mul]; omega

theorem sum_hole1 {α : Type} [DecidableEq α] (V : List α) (hV : V.Nodup) (g : α → Nat) :
    (V.map fun x => ((V.erase x).map g).sum).sum = (V.length - 1) * (V.map g).sum := by
  have h1 : (V.map fun x => ((V.erase x).map g).sum).sum =
      (V.map fun x => (V.map fun b => if b = x then 0 else g b).sum).sum := by
    congr 1; apply List.map_congr_left; intro x _; exact sum_map_erase_eq V hV x g
  rw [h1, sum_sum_swap]
  have h2 : (V.map fun b => (V.map fun x => if b = x then 0 else g b).sum).sum =
      (V.map fun b => (V.length - 1) * g b).sum := by
    congr 1; apply List.map_congr_left
    intro b hb
    exact sum_hole1_pt V hV b hb (g b)
  rw [h2, sum_map_mul_const]

theorem sum_hole2 {α : Type} [DecidableEq α] (V : List α) (hV : V.Nodup) (f : α → α → Nat) :
    (V.map fun x =>
      ((V.erase x).map fun a => (((V.erase x).erase a).map fun b => f a b).sum).sum).sum =
    (V.length - 2) * (V.map fun a => ((V.erase a).map fun b => f a b).sum).sum := by
  have h1 : (V.map fun x =>
      ((V.erase x).map fun a => (((V.erase x).erase a).map fun b => f a b).sum).sum).sum =
      (V.map fun x => (V.map fun a => (V.map fun b =>
        if x = a || x = b || a = b then 0 else f a b).sum).sum).sum := by
    congr 1; apply List.map_congr_left; intro x _
    have hinner : ((V.erase x).map fun a => (((V.erase x).erase a).map fun b => f a b).sum).sum =
        ((V.erase x).map fun a => (V.map fun b => if b = x || b = a then 0 else f a b).sum).sum := by
      congr 1; apply List.map_congr_left; intro a _
      rw [sum_map_erase_eq (V.erase x) (hV.erase x) a, sum_map_erase_eq V hV x]
      congr 1; apply List.map_congr_left; intro b _
      by_cases hbx : b = x <;> by_cases hba : b = a <;> simp [hbx, hba]
    rw [hinner, sum_map_erase_eq V hV x]
    congr 1; apply List.map_congr_left; intro a _
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte]
      have hz0 : (V.map fun b => if a = a || a = b || a = b then 0 else f a b).sum = 0 := by
        calc (V.map fun b => if a = a || a = b || a = b then 0 else f a b).sum
            = (V.map fun _ => 0).sum := by
              congr 1; apply List.map_congr_left; intro b _; simp
          _ = 0 := by simp [sum_map_const]
      simpa using hz0.symm
    · simp only [hax, ↓reduceIte]
      congr 1; apply List.map_congr_left; intro b _
      by_cases hbx : b = x <;> by_cases hba : b = a
      · have : (decide (b = x) || decide (b = a)) = true := by simp [hbx]
        have : (decide (x = a) || decide (x = b) || decide (a = b)) = true := by simp [hbx.symm]
        simp_all
      · have h1 : (decide (b = x) || decide (b = a)) = true := by simp [hbx]
        have h2 : (decide (x = a) || decide (x = b) || decide (a = b)) = true := by simp [hbx.symm]
        simp [h1, h2]
      · have h1 : (decide (b = x) || decide (b = a)) = true := by simp [hba]
        have h2 : (decide (x = a) || decide (x = b) || decide (a = b)) = true := by simp [hba.symm]
        simp [h1, h2]
      · have hxa : x ≠ a := fun h => hax h.symm
        have hxb : x ≠ b := fun h => hbx h.symm
        have hab : a ≠ b := fun h => hba h.symm
        have h1 : (decide (b = x) || decide (b = a)) = false := by simp [hbx, hba]
        have h2 : (decide (x = a) || decide (x = b) || decide (a = b)) = false := by simp [hxa, hxb, hab]
        simp [h1, h2]
  rw [h1]
  have hswap1 :
      (V.map fun x => (V.map fun a => (V.map fun b =>
        if x = a || x = b || a = b then 0 else f a b).sum).sum).sum =
      (V.map fun a => (V.map fun b => (V.map fun x =>
        if x = a || x = b || a = b then 0 else f a b).sum).sum).sum := by
    rw [sum_sum_swap]
    congr 1; apply List.map_congr_left; intro a _
    exact sum_sum_swap V V _
  rw [hswap1]
  have h2 :
      (V.map fun a => (V.map fun b => (V.map fun x =>
        if x = a || x = b || a = b then 0 else f a b).sum).sum).sum =
      (V.map fun a => (V.map fun b =>
        if a = b then 0 else (V.length - 2) * f a b).sum).sum := by
    congr 1; apply List.map_congr_left; intro a ha
    congr 1; apply List.map_congr_left; intro b hb
    by_cases hab : a = b
    · subst hab
      have hz0 : (V.map fun x => if x = a || x = a || a = a then 0 else f a a).sum = 0 := by
        calc (V.map fun x => if x = a || x = a || a = a then 0 else f a a).sum
            = (V.map fun _ => 0).sum := by
              congr 1; apply List.map_congr_left; intro x _
              have : (decide (x = a) || decide (x = a) || decide (a = a)) = true := by simp
              rw [this]; rfl
          _ = 0 := by simp [sum_map_const]
      rw [hz0]
      simp
    · have hpart : (V.map fun x => if x = a || x = b || a = b then 0 else f a b).sum =
          (V.map fun x => if x = a || x = b then 0 else f a b).sum := by
        congr 1; apply List.map_congr_left; intro x _; simp [hab]
      rw [hpart]
      simp only [hab, ↓reduceIte]
      have hcnt2 : ∀ (W : List α), W.Nodup → a ∈ W → b ∈ W →
          (W.map fun x => if x = a || x = b then 0 else f a b).sum = (W.length - 2) * f a b := by
        intro W hW haW hbW
        induction W with
        | nil => cases haW
        | cons y ys ih =>
          have hnd := List.nodup_cons.mp hW
          by_cases hya : y = a
          · subst hya
            have hby : y ≠ b := hab
            have hb_ys : b ∈ ys := by
              rcases List.mem_cons.mp hbW with rfl | hmem; exact absurd rfl hby; exact hmem
            simp only [List.map_cons, List.sum_cons, List.length_cons,
              decide_true, Bool.true_or, ↓reduceIte, Nat.zero_add]
            have hc1 : (ys.map fun x => if x = y || x = b then 0 else f y b).sum =
                (ys.map fun x => if b = x then 0 else f y b).sum := by
              congr 1; apply List.map_congr_left; intro x hx
              have hxy : x ≠ y := fun heq => hnd.1 (heq ▸ hx)
              by_cases hxb : x = b
              · simp [hxb]
              · have hbx : b ≠ x := fun h => hxb h.symm
                simp [hxy, hxb, hbx]
            rw [hc1, sum_hole1_pt ys hnd.2 b hb_ys (f y b)]
            have : (ys.length + 1) - 2 = ys.length - 1 := by omega
            rw [this]
          · by_cases hyb : y = b
            · subst hyb
              have ha_ys : a ∈ ys := by
                rcases List.mem_cons.mp haW with rfl | hmem; exact absurd rfl hya; exact hmem
              simp only [List.map_cons, List.sum_cons, List.length_cons,
                decide_true, Bool.or_true, ↓reduceIte, Nat.zero_add]
              have hc1 : (ys.map fun x => if x = a || x = y then 0 else f a y).sum =
                  (ys.map fun x => if a = x then 0 else f a y).sum := by
                congr 1; apply List.map_congr_left; intro x hx
                have hxy : x ≠ y := fun heq => hnd.1 (heq ▸ hx)
                by_cases hxa : x = a
                · simp [hxa]
                · have hax : a ≠ x := fun h => hxa h.symm
                  simp [hxy, hxa, hax]
              rw [hc1, sum_hole1_pt ys hnd.2 a ha_ys (f a y)]
              have : (ys.length + 1) - 2 = ys.length - 1 := by omega
              rw [this]
            · have ha_ys : a ∈ ys := by
                rcases List.mem_cons.mp haW with rfl | hmem; exact absurd rfl hya; exact hmem
              have hb_ys : b ∈ ys := by
                rcases List.mem_cons.mp hbW with rfl | hmem; exact absurd rfl hyb; exact hmem
              have hhead1 : (if (decide (y = a) || decide (y = b)) = true then 0 else f a b) = f a b := by
                simp [hya, hyb]
              simp only [List.map_cons, List.sum_cons, hhead1, List.length_cons]
              rw [ih hnd.2 ha_ys hb_ys]
              have hlen_ys : 2 ≤ ys.length := by
                have := length_le_of_nodup_subset [a, b] ys
                  (List.nodup_cons.mpr ⟨by simp [hab], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
                simpa using this
              cases hyl : ys.length with
              | zero => omega
              | succ m =>
                cases m with
                | zero => omega
                | succ m2 => simp [Nat.succ_mul]; omega
      exact hcnt2 V hV ha hb
  rw [h2]
  have h3 : (V.map fun a => (V.map fun b => if a = b then 0 else (V.length - 2) * f a b).sum).sum =
      (V.length - 2) * (V.map fun a => ((V.erase a).map fun b => f a b).sum).sum := by
    rw [← sum_map_mul_const V (V.length - 2) (fun a => ((V.erase a).map fun b => f a b).sum)]
    congr 1; apply List.map_congr_left; intro a _
    rw [sum_map_erase_eq V hV a (f a)]
    rw [← sum_map_mul_const]
    congr 1; apply List.map_congr_left; intro b _
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := fun h => hab h.symm
      simp only [hab, hba, ↓reduceIte]
  exact h3

theorem sum_kTuples_one {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (V : List α), V.Nodup → k ≤ V.length → ∀ (j : Nat), j < k →
      ∀ (g : α → Nat) (d : α),
        V.length * ((kTuples V k).map fun L => g (L.getD j d)).sum =
        (kTuples V k).length * (V.map g).sum
  | 0, _, _, _, _, hj, _, _ => by omega
  | k + 1, V, hV, hk, j, hj, g, d => by
    have hVne : V ≠ [] := by
      intro hnil; subst hnil; simp at hk
    rcases List.exists_mem_of_ne_nil V hVne with ⟨x₀, hx₀⟩
    have hklen := kTuples_length_step k V hV hx₀
    have hkdef : kTuples V (k + 1) = V.flatMap fun x => (kTuples (V.erase x) k).map (x :: ·) := rfl
    rw [hkdef, sum_map_flatMap]
    cases j with
    | zero =>
      have hconst : ∀ x ∈ V,
          (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD 0 d)).sum =
          (kTuples (V.erase x₀) k).length * g x := by
        intro x hx
        have hlenx : (kTuples (V.erase x) k).length = (kTuples (V.erase x₀) k).length := by
          apply kTuples_length_const k _ _ (hV.erase x) (hV.erase x₀)
          have h1 := length_erase_of_mem hx
          have h2 := length_erase_of_mem hx₀
          omega
        calc (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD 0 d)).sum
            = ((kTuples (V.erase x) k).map fun _ => g x).sum := by
              rw [List.map_map]; congr 1
          _ = (kTuples (V.erase x) k).length * g x := sum_map_const _ _
          _ = (kTuples (V.erase x₀) k).length * g x := by rw [hlenx]
      have hmap : (V.map fun x => (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD 0 d)).sum).sum =
          (kTuples (V.erase x₀) k).length * (V.map g).sum := by
        calc (V.map fun x => (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD 0 d)).sum).sum
            = (V.map fun x => (kTuples (V.erase x₀) k).length * g x).sum := by
              congr 1; apply List.map_congr_left; exact hconst
          _ = (kTuples (V.erase x₀) k).length * (V.map g).sum := sum_map_mul_const _ _ _
      rw [hmap, ← hkdef, hklen]
      rw [Nat.mul_assoc]
    | succ j' =>
      have hk1 : k ≥ 1 := by omega
      have hV2 : V.length ≥ 2 := by omega
      have hih : ∀ x ∈ V,
          (V.length - 1) * (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD (j' + 1) d)).sum =
          (kTuples (V.erase x₀) k).length * ((V.erase x).map g).sum := by
        intro x hx
        have hxlen : (V.erase x).length = V.length - 1 := by
          have := length_erase_of_mem hx; omega
        have hlenx : (kTuples (V.erase x) k).length = (kTuples (V.erase x₀) k).length := by
          apply kTuples_length_const k _ _ (hV.erase x) (hV.erase x₀)
          have h1 := length_erase_of_mem hx; have h2 := length_erase_of_mem hx₀; omega
        have ih := sum_kTuples_one k (V.erase x) (hV.erase x) (by omega) j' (by omega) g d
        rw [hxlen, hlenx] at ih
        have hget : (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD (j' + 1) d)).sum =
            ((kTuples (V.erase x) k).map fun L => g (L.getD j' d)).sum := by
          rw [List.map_map]; rfl
        rw [hget]
        exact ih
      have hsum_all : (V.length - 1) *
          (V.map fun x => (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD (j' + 1) d)).sum).sum =
          (kTuples (V.erase x₀) k).length * (V.map fun x => ((V.erase x).map g).sum).sum := by
        rw [← sum_map_mul_const, ← sum_map_mul_const]
        congr 1; apply List.map_congr_left; exact hih
      rw [sum_hole1 V hV g] at hsum_all
      have hpos : 0 < V.length - 1 := by omega
      have hcancel : (V.map fun x => (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD (j' + 1) d)).sum).sum =
          (kTuples (V.erase x₀) k).length * (V.map g).sum := by
        have hmul : (V.length - 1) *
            (V.map fun x => (((kTuples (V.erase x) k).map (x :: ·)).map fun L => g (L.getD (j' + 1) d)).sum).sum =
            (V.length - 1) * ((kTuples (V.erase x₀) k).length * (V.map g).sum) := by
          calc _ = (kTuples (V.erase x₀) k).length * ((V.length - 1) * (V.map g).sum) := hsum_all
            _ = (V.length - 1) * ((kTuples (V.erase x₀) k).length * (V.map g).sum) := by
              simp [Nat.mul_assoc, Nat.mul_comm]
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      rw [hcancel, ← hkdef, hklen]
      rw [Nat.mul_assoc]

theorem sum_kTuples_two {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (V : List α), V.Nodup → k ≤ V.length → ∀ (i j : Nat), i < k → j < k → i ≠ j →
      ∀ (f : α → α → Nat) (d : α),
        V.length * (V.length - 1) * ((kTuples V k).map fun L => f (L.getD i d) (L.getD j d)).sum =
        (kTuples V k).length * (V.map fun a => ((V.erase a).map fun b => f a b).sum).sum
  | 0, _, _, _, _, _, hi, _, _, _, _ => by omega
  | 1, _, _, _, _, _, hi, hj, hne, _, _ => by omega
  | k + 2, V, hV, hk, i, j, hi, hj, hne, f, d => by
    have hVne : V ≠ [] := by intro hnil; subst hnil; simp at hk
    rcases List.exists_mem_of_ne_nil V hVne with ⟨x₀, hx₀⟩
    have hklen := kTuples_length_step (k + 1) V hV hx₀
    have hswap_ab : ∀ (W : List α), W.Nodup →
        (W.map fun a => ((W.erase a).map fun b => f b a).sum).sum =
        (W.map fun a => ((W.erase a).map fun b => f a b).sum).sum := by
      intro W hW
      have ha : (W.map fun a => ((W.erase a).map fun b => f b a).sum).sum =
          (W.map fun a => (W.map fun b => if b = a then 0 else f b a).sum).sum := by
        congr 1; apply List.map_congr_left; intro a _; exact sum_map_erase_eq W hW a (fun b => f b a)
      have hb : (W.map fun a => ((W.erase a).map fun b => f a b).sum).sum =
          (W.map fun a => (W.map fun b => if b = a then 0 else f a b).sum).sum := by
        congr 1; apply List.map_congr_left; intro a _; exact sum_map_erase_eq W hW a (fun b => f a b)
      rw [ha, hb, sum_sum_swap]
      congr 1; apply List.map_congr_left; intro b _
      congr 1; apply List.map_congr_left; intro a _
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := fun h => hab h.symm
        simp only [hab, hba, ↓reduceIte]
    have hkdef : kTuples V (k + 2) = V.flatMap fun x => (kTuples (V.erase x) (k + 1)).map (x :: ·) := rfl
    rw [hkdef, sum_map_flatMap]
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hstep : ∀ x ∈ V,
            (V.length - 1) * (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD 0 d) (L.getD (j' + 1) d)).sum =
            (kTuples (V.erase x₀) (k + 1)).length * ((V.erase x).map fun b => f x b).sum := by
          intro x hx
          have hxlen : (V.erase x).length = V.length - 1 := by
            have := length_erase_of_mem hx; omega
          have hlenx : (kTuples (V.erase x) (k + 1)).length = (kTuples (V.erase x₀) (k + 1)).length := by
            apply kTuples_length_const (k + 1) _ _ (hV.erase x) (hV.erase x₀)
            have h1 := length_erase_of_mem hx; have h2 := length_erase_of_mem hx₀; omega
          have h1 := sum_kTuples_one (k + 1) (V.erase x) (hV.erase x) (by omega) j' (by omega) (f x) d
          rw [hxlen, hlenx] at h1
          have hget : (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD 0 d) (L.getD (j' + 1) d)).sum =
              ((kTuples (V.erase x) (k + 1)).map fun L => f x (L.getD j' d)).sum := by
            rw [List.map_map]; rfl
          rw [hget]
          exact h1
        have hsum_all : (V.length - 1) *
            (V.map fun x => (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD 0 d) (L.getD (j' + 1) d)).sum).sum =
            (kTuples (V.erase x₀) (k + 1)).length * (V.map fun x => ((V.erase x).map fun b => f x b).sum).sum := by
          rw [← sum_map_mul_const, ← sum_map_mul_const]
          congr 1; apply List.map_congr_left; exact hstep
        calc V.length * (V.length - 1) * _
            = V.length * ((V.length - 1) * _) := Nat.mul_assoc _ _ _
          _ = V.length * ((kTuples (V.erase x₀) (k + 1)).length * _) := by rw [hsum_all]
          _ = (V.length * (kTuples (V.erase x₀) (k + 1)).length) * _ := (Nat.mul_assoc _ _ _).symm
          _ = (kTuples V (k + 2)).length * _ := by rw [← hklen]
    | succ i' =>
      cases j with
      | zero =>
        have hstep : ∀ x ∈ V,
            (V.length - 1) * (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD (i' + 1) d) (L.getD 0 d)).sum =
            (kTuples (V.erase x₀) (k + 1)).length * ((V.erase x).map fun a => f a x).sum := by
          intro x hx
          have hxlen : (V.erase x).length = V.length - 1 := by
            have := length_erase_of_mem hx; omega
          have hlenx : (kTuples (V.erase x) (k + 1)).length = (kTuples (V.erase x₀) (k + 1)).length := by
            apply kTuples_length_const (k + 1) _ _ (hV.erase x) (hV.erase x₀)
            have h1 := length_erase_of_mem hx; have h2 := length_erase_of_mem hx₀; omega
          have h1 := sum_kTuples_one (k + 1) (V.erase x) (hV.erase x) (by omega) i' (by omega) (fun a => f a x) d
          rw [hxlen, hlenx] at h1
          have hget : (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD (i' + 1) d) (L.getD 0 d)).sum =
              ((kTuples (V.erase x) (k + 1)).map fun L => f (L.getD i' d) x).sum := by
            rw [List.map_map]; rfl
          rw [hget]
          exact h1
        have hsum_all : (V.length - 1) *
            (V.map fun x => (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD (i' + 1) d) (L.getD 0 d)).sum).sum =
            (kTuples (V.erase x₀) (k + 1)).length * (V.map fun x => ((V.erase x).map fun a => f a x).sum).sum := by
          rw [← sum_map_mul_const, ← sum_map_mul_const]
          congr 1; apply List.map_congr_left; exact hstep
        rw [hswap_ab V hV] at hsum_all
        calc V.length * (V.length - 1) * _
            = V.length * ((V.length - 1) * _) := Nat.mul_assoc _ _ _
          _ = V.length * ((kTuples (V.erase x₀) (k + 1)).length * _) := by rw [hsum_all]
          _ = (V.length * (kTuples (V.erase x₀) (k + 1)).length) * _ := (Nat.mul_assoc _ _ _).symm
          _ = (kTuples V (k + 2)).length * _ := by rw [← hklen]
      | succ j' =>
        have hkpos : k ≥ 1 := by omega
        have hV3 : V.length ≥ 3 := by omega
        have hstep : ∀ x ∈ V,
            (V.length - 1) * (V.length - 2) *
              (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
                f (L.getD (i' + 1) d) (L.getD (j' + 1) d)).sum =
            (kTuples (V.erase x₀) (k + 1)).length *
              ((V.erase x).map fun a => (((V.erase x).erase a).map fun b => f a b).sum).sum := by
          intro x hx
          have hxlen : (V.erase x).length = V.length - 1 := by
            have := length_erase_of_mem hx; omega
          have hlenx : (kTuples (V.erase x) (k + 1)).length = (kTuples (V.erase x₀) (k + 1)).length := by
            apply kTuples_length_const (k + 1) _ _ (hV.erase x) (hV.erase x₀)
            have h1 := length_erase_of_mem hx; have h2 := length_erase_of_mem hx₀; omega
          have ih := sum_kTuples_two (k + 1) (V.erase x) (hV.erase x) (by omega) i' j'
            (by omega) (by omega) (by omega) f d
          rw [hxlen, show V.length - 1 - 1 = V.length - 2 by omega, hlenx] at ih
          have hget : (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD (i' + 1) d) (L.getD (j' + 1) d)).sum =
              ((kTuples (V.erase x) (k + 1)).map fun L => f (L.getD i' d) (L.getD j' d)).sum := by
            rw [List.map_map]; rfl
          rw [hget]
          exact ih
        have hsum_all : (V.length - 1) * (V.length - 2) *
            (V.map fun x => (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD (i' + 1) d) (L.getD (j' + 1) d)).sum).sum =
            (kTuples (V.erase x₀) (k + 1)).length *
              (V.map fun x => ((V.erase x).map fun a => (((V.erase x).erase a).map fun b => f a b).sum).sum).sum := by
          rw [← sum_map_mul_const, ← sum_map_mul_const]
          congr 1; apply List.map_congr_left; exact hstep
        rw [sum_hole2 V hV f] at hsum_all
        have hpos2 : 0 < V.length - 2 := by omega
        have hcancel : (V.length - 1) *
            (V.map fun x => (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
              f (L.getD (i' + 1) d) (L.getD (j' + 1) d)).sum).sum =
            (kTuples (V.erase x₀) (k + 1)).length *
              (V.map fun a => ((V.erase a).map fun b => f a b).sum).sum := by
          let S_lhs := (V.map fun x => (((kTuples (V.erase x) (k + 1)).map (x :: ·)).map fun L =>
            f (L.getD (i' + 1) d) (L.getD (j' + 1) d)).sum).sum
          let S_rhs := (V.map fun a => ((V.erase a).map fun b => f a b).sum).sum
          have hmul : (V.length - 2) * ((V.length - 1) * S_lhs) =
              (V.length - 2) * ((kTuples (V.erase x₀) (k + 1)).length * S_rhs) := by
            calc (V.length - 2) * ((V.length - 1) * S_lhs)
                = (V.length - 1) * (V.length - 2) * S_lhs := (Nat.mul_left_comm _ _ _).trans (Nat.mul_assoc _ _ _).symm
              _ = (kTuples (V.erase x₀) (k + 1)).length * ((V.length - 2) * S_rhs) := hsum_all
              _ = (V.length - 2) * ((kTuples (V.erase x₀) (k + 1)).length * S_rhs) := Nat.mul_left_comm _ _ _
          exact Nat.eq_of_mul_eq_mul_left hpos2 hmul
        calc V.length * (V.length - 1) * _
            = V.length * ((V.length - 1) * _) := Nat.mul_assoc _ _ _
          _ = V.length * ((kTuples (V.erase x₀) (k + 1)).length * _) := by rw [hcancel]
          _ = (V.length * (kTuples (V.erase x₀) (k + 1)).length) * _ := (Nat.mul_assoc _ _ _).symm
          _ = (kTuples V (k + 2)).length * _ := by rw [← hklen]

theorem exists_kTuple_pair_sum_ge {β : Type} [DecidableEq β]
    (t₁ M₁ : Nat) (_ht₁ : 2 ≤ t₁) (hle : t₁ ≤ M₁)
    (V : List β) (hV : V.Nodup) (hVlen : V.length = M₁)
    (S_in : List (Nat × Nat)) (hSin : ∀ p ∈ S_in, p.1 < t₁ ∧ p.2 < t₁ ∧ p.1 ≠ p.2)
    (wfn : β → β → Nat) (d : β) :
    ∃ L ∈ kTuples V t₁,
      S_in.length * (V.map fun a => ((V.erase a).map fun b => wfn a b).sum).sum ≤
      M₁ * (M₁ - 1) * (S_in.map fun p => wfn (L.getD p.1 d) (L.getD p.2 d)).sum := by
  let P := kTuples V t₁
  have hPne : P ≠ [] := kTuples_ne_nil t₁ V hV (by omega)
  let totalW := (V.map fun a => ((V.erase a).map fun b => wfn a b).sum).sum
  have hsum : P.length * (S_in.length * totalW) ≤
      (P.map fun L => M₁ * (M₁ - 1) * (S_in.map fun p => wfn (L.getD p.1 d) (L.getD p.2 d)).sum).sum := by
    have h1 : (P.map fun L => M₁ * (M₁ - 1) * (S_in.map fun p => wfn (L.getD p.1 d) (L.getD p.2 d)).sum).sum =
        (S_in.map fun p => M₁ * (M₁ - 1) * (P.map fun L => wfn (L.getD p.1 d) (L.getD p.2 d)).sum).sum := by
      rw [sum_map_mul_const, sum_sum_swap P S_in]
      rw [← sum_map_mul_const]
    have h2 : (S_in.map fun p => M₁ * (M₁ - 1) * (P.map fun L => wfn (L.getD p.1 d) (L.getD p.2 d)).sum).sum =
        S_in.length * (P.length * totalW) := by
      calc (S_in.map fun p => M₁ * (M₁ - 1) * (P.map fun L => wfn (L.getD p.1 d) (L.getD p.2 d)).sum).sum
          = (S_in.map fun _ => P.length * totalW).sum := by
            congr 1; apply List.map_congr_left
            intro p hp
            have hpt := hSin p hp
            have hm := sum_kTuples_two t₁ V hV (by omega) p.1 p.2 hpt.1 hpt.2.1 hpt.2.2 wfn d
            rw [hVlen] at hm
            exact hm
        _ = S_in.length * (P.length * totalW) := sum_map_const _ _
    rw [h1, h2]
    exact Nat.le_of_eq (Nat.mul_left_comm _ _ _)
  exact list_pigeonhole_ge P _ (S_in.length * totalW) hPne hsum

/-! ## Section 3: Elementary Zero-Sidorenko Theorem `R(K_3, F) ≤ |V(F)| + 2 e(F)` -/

theorem nodup_sublist_sum_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (S T : List α), S.Nodup → (∀ x ∈ S, x ∈ T) → (S.map f).sum ≤ (T.map f).sum
  | [], _, _, _ => by simp
  | x :: xs, T, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have hxT : x ∈ T := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ T.erase x := fun y hy =>
      mem_erase_of_ne (hsub y (List.mem_cons_of_mem _ hy)) (fun heq => hnd'.1 (heq ▸ hy))
    have ih := nodup_sublist_sum_le f xs (T.erase x) hnd'.2 hsub'
    have hsplit : (T.map f).sum = f x + ((T.erase x).map f).sum := by
      clear ih hsub' hsub hnd' hnd
      induction T with
      | nil => cases hxT
      | cons z zs ihT =>
        simp only [List.erase_cons]
        split
        · next hz =>
          simp only [beq_iff_eq] at hz
          subst hz
          simp [List.map_cons, List.sum_cons]
        · next hz =>
          simp only [beq_iff_eq] at hz
          have hxz : x ∈ zs := by
            rcases List.mem_cons.mp hxT with rfl | hmem; exact absurd rfl hz; exact hmem
          simp only [List.map_cons, List.sum_cons, ihT hxz]
          omega
    simp only [List.map_cons, List.sum_cons]
    omega

theorem nodup_snd_inj {α β : Type} :
    ∀ (M : List (α × β)), (M.map Prod.snd).Nodup → ∀ {a b : α} {z : β},
      (a, z) ∈ M → (b, z) ∈ M → a = b
  | [], _, _, _, _, h, _ => by cases h
  | p :: ps, h2, a, b, z, ha, hb => by
    have hnd := List.nodup_cons.mp h2
    rcases List.mem_cons.mp ha with hpa | ha' <;> rcases List.mem_cons.mp hb with hpb | hb'
    · exact (congrArg Prod.fst hpa).trans (congrArg Prod.fst hpb).symm
    · exfalso
      have hpsnd : p.2 = z := by have := congrArg Prod.snd hpa; exact this.symm
      exact hnd.1 (hpsnd ▸ List.mem_map.mpr ⟨(b, z), hb', rfl⟩)
    · exfalso
      have hpsnd : p.2 = z := by have := congrArg Prod.snd hpb; exact this.symm
      exact hnd.1 (hpsnd ▸ List.mem_map.mpr ⟨(a, z), ha', rfl⟩)
    · exact nodup_snd_inj ps hnd.2 ha' hb'

theorem list_pairs_to_fun {α β : Type} [DecidableEq α] [Inhabited β]
    (U : List α) (M : List (α × β))
    (_h1 : (M.map Prod.fst).Nodup) (h2 : (M.map Prod.snd).Nodup)
    (hcov : ∀ x ∈ U, ∃ p ∈ M, p.1 = x) :
    ∃ f : α → β,
      (∀ x ∈ U, (x, f x) ∈ M) ∧
      (∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y) := by
  let f : α → β := fun x =>
    match M.find? (fun (p : α × β) => decide (p.1 = x)) with
    | some p => p.2
    | none => default
  have hmem : ∀ x ∈ U, (x, f x) ∈ M := by
    intro x hx
    rcases hcov x hx with ⟨p, hpM, hpx⟩
    have hsome : ∃ q, M.find? (fun (p : α × β) => decide (p.1 = x)) = some q := by
      cases hf : M.find? (fun (p : α × β) => decide (p.1 = x)) with
      | none =>
        have hf_none := List.find?_eq_none.mp hf p hpM
        simp [hpx] at hf_none
      | some q => exact ⟨q, rfl⟩
    rcases hsome with ⟨q, hq⟩
    have hq_mem : q ∈ M := List.mem_of_find?_eq_some hq
    have hq_pred : decide (q.1 = x) = true := List.find?_some (p := fun (p : α × β) => decide (p.1 = x)) hq
    have hq1 : q.1 = x := by simp at hq_pred; exact hq_pred
    have hfx : f x = q.2 := by dsimp [f]; rw [hq]
    rw [hfx, ← hq1]
    exact hq_mem
  refine ⟨f, hmem, fun x hx y hy hxy => ?_⟩
  have hxM := hmem x hx
  have hyM := hmem y hy
  rw [hxy] at hxM
  exact nodup_snd_inj M h2 hxM hyM

theorem exists_mem_not_mem_of_length_lt {α : Type} [DecidableEq α]
    (T F : List α) (hT : T.Nodup) (hlt : F.length < T.length) :
    ∃ x ∈ T, x ∉ F := by
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ x ∈ T, x ∈ F := by
    intro x hx
    apply Classical.byContradiction
    intro hxf
    exact hno ⟨x, hx, hxf⟩
  have hle := length_le_of_nodup_subset T F hT hsub
  omega

theorem ramsey_K3_le_v_add_two_e {t p : Nat} (F : SimpleGraph t) (R : SimpleGraph p)
    (htf : R.IsTriangleFree) (hbound : t + 2 * F.edgeCount ≤ p) :
    F.EmbedsInCompl R := by
  cases t with
  | zero =>
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ t' =>
    have hp_pos : 0 < p := by omega
    letI : Inhabited (Fin p) := ⟨⟨0, hp_pos⟩⟩
    rcases R.exists_maxIndep with ⟨I, hI, hImax⟩
    let M := I.length
    by_cases hMt : Nat.succ t' ≤ M
    · rcases fin_inject_of_card_le (List.finRange (Nat.succ t')) I
          (List.nodup_finRange _) hI.1 (by simpa [List.length_finRange] using hMt) with
        ⟨pairs, _, h1, h2, hmem, hcov⟩
      rcases list_pairs_to_fun (List.finRange (Nat.succ t')) pairs h1 h2 hcov with
        ⟨f, hfmem, hfinj⟩
      refine ⟨f, fun u v huv => hfinj u (List.mem_finRange u) v (List.mem_finRange v) huv, ?_⟩
      intro u v _
      exact hI.2 _ (hmem _ (hfmem u (List.mem_finRange u))).2
        _ (hmem _ (hfmem v (List.mem_finRange v))).2
    · have hMlt : M < Nat.succ t' := Nat.lt_of_not_le hMt
      let vs := sortDesc F.deg (List.finRange (Nat.succ t'))
      have hvs_nd : vs.Nodup := nodup_sortDesc F.deg (List.nodup_finRange _)
      have hvs_len : vs.length = Nat.succ t' := by simp [vs, length_sortDesc, List.length_finRange]
      have hvs_pw : vs.Pairwise (fun a b => F.deg a ≥ F.deg b) := sortDesc_pairwise F.deg _
      have hvs_mem : ∀ x : Fin (Nat.succ t'), x ∈ vs := fun x =>
        (mem_sortDesc F.deg x _).mpr (List.mem_finRange x)
      let vs₁ := vs.take M
      let vs₂ := vs.drop M
      have hsplit : vs₁ ++ vs₂ = vs := List.take_append_drop M vs
      have hvs₁_nd : vs₁.Nodup := by
        have := hsplit ▸ hvs_nd
        exact (List.nodup_append.mp this).1
      have hvs₁_len : vs₁.length = M := List.length_take_of_le (by omega)
      rcases fin_inject_of_card_le vs₁ I hvs₁_nd hI.1 (by omega) with
        ⟨acc₀, hacc₀_len, hacc₀_1, hacc₀_2, hacc₀_mem, hacc₀_cov⟩
      have hvs₂_bound : ∀ v ∈ vs₂, M * F.deg v ≤ 2 * F.edgeCount := by
        intro v hv
        have hpw_ge : ∀ u ∈ vs₁, F.deg u ≥ F.deg v := by
          intro u hu
          have hpw_split : (vs₁ ++ vs₂).Pairwise (fun a b => F.deg a ≥ F.deg b) := by
            rw [hsplit]; exact hvs_pw
          exact (List.pairwise_append.mp hpw_split).2.2 u hu v hv
        have hdisj : v ∉ vs₁ := by
          have hnd_split : (vs₁ ++ vs₂).Nodup := by rw [hsplit]; exact hvs_nd
          intro hvu
          exact (List.nodup_append.mp hnd_split).2.2 v hvu v hv rfl
        have hv_vs : v ∈ vs := hsplit ▸ List.mem_append_right _ hv
        have hsum_v : (v :: vs₁).Nodup ∧ (∀ x ∈ v :: vs₁, x ∈ vs) :=
          ⟨List.nodup_cons.mpr ⟨hdisj, hvs₁_nd⟩, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxu
            · exact hv_vs
            · exact hsplit ▸ List.mem_append_left _ hxu⟩
        have hsum_le : F.deg v + (vs₁.map F.deg).sum ≤ (vs.map F.deg).sum := by
          calc F.deg v + (vs₁.map F.deg).sum
              = ((v :: vs₁).map F.deg).sum := by simp [List.map_cons, List.sum_cons]
            _ ≤ (vs.map F.deg).sum := nodup_sublist_sum_le F.deg (v :: vs₁) vs hsum_v.1 hsum_v.2
        have hvs_sum : (vs.map F.deg).sum = 2 * F.edgeCount := by
          rw [sum_map_sortDesc, ← two_mul_edgeCount_eq_sum_deg]
        have hm_sum : M * F.deg v ≤ (vs₁.map F.deg).sum := by
          rw [← hvs₁_len]
          exact const_le_sum_map vs₁ F.deg (F.deg v) hpw_ge
        omega
      -- Extend `acc₀` greedily across any tail `T`
      have hR_deg : ∀ y : Fin p, R.deg y ≤ M := by
        intro y
        exact hImax _ (R.deg_le_indep_of_triangleFree htf y)
      have hnodup_fst_filter : ∀ (L : List (Fin (Nat.succ t') × Fin p)) (q : Fin (Nat.succ t') → Bool),
          (L.map Prod.fst).Nodup → ((L.filter fun r => q r.1).map Prod.fst).Nodup := by
        intro L qf hL
        induction L with
        | nil => simp
        | cons r rs ihr =>
          have hndq := List.nodup_cons.mp hL
          simp only [List.filter_cons]
          split
          · refine List.nodup_cons.mpr ⟨?_, ihr hndq.2⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨z, hz, hzf⟩
            exact hndq.1 (hzf ▸ List.mem_map.mpr ⟨z, (List.mem_filter.mp hz).1, rfl⟩)
          · exact ihr hndq.2
      have hextend : ∀ (T : List (Fin (Nat.succ t'))) (acc : List (Fin (Nat.succ t') × Fin p)),
          T.Nodup →
          (acc.map Prod.fst).Nodup →
          (acc.map Prod.snd).Nodup →
          acc.length + T.length = Nat.succ t' →
          (∀ u ∈ T, u ∉ acc.map Prod.fst) →
          (∀ u ∈ T, M * F.deg u ≤ 2 * F.edgeCount) →
          (∀ q ∈ acc, ∀ q' ∈ acc, F.adj q.1 q'.1 = true → R.adj q.2 q'.2 = false) →
          ∃ res : List (Fin (Nat.succ t') × Fin p),
            (res.map Prod.fst).Nodup ∧
            (res.map Prod.snd).Nodup ∧
            (∀ u : Fin (Nat.succ t'), (∃ q ∈ acc, q.1 = u) ∨ u ∈ T → ∃ q ∈ res, q.1 = u) ∧
            (∀ q ∈ res, ∀ q' ∈ res, F.adj q.1 q'.1 = true → R.adj q.2 q'.2 = false) := by
        intro T
        induction T with
        | nil =>
          intro acc _ hnd1 hnd2 _ _ _ hadj
          exact ⟨acc, hnd1, hnd2, (fun u hu => by rcases hu with h | h; exact h; cases h), hadj⟩
        | cons v Ts ih =>
          intro acc hTnd hnd1 hnd2 hlen hdisj hdeg_T hadj
          have hv_not : v ∉ acc.map Prod.fst := hdisj v List.mem_cons_self
          have hv_deg : M * F.deg v ≤ 2 * F.edgeCount := hdeg_T v List.mem_cons_self
          let adjAcc := acc.filter fun q => F.adj v q.1
          let forb := acc.map Prod.snd ++ adjAcc.flatMap fun q => (List.finRange p).filter fun y => R.adj q.2 y
          have hadjAcc_le : adjAcc.length ≤ F.deg v := by
            have hnd_fst : (adjAcc.map Prod.fst).Nodup := hnodup_fst_filter acc (F.adj v) hnd1
            have hle := length_le_of_nodup_subset (adjAcc.map Prod.fst)
              ((List.finRange (Nat.succ t')).filter fun u => F.adj v u) hnd_fst (by
                intro u hu
                rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩
                exact List.mem_filter.mpr ⟨List.mem_finRange q.1, (List.mem_filter.mp hq).2⟩)
            simpa [SimpleGraph.deg, List.length_map] using hle
          have hforb_le : forb.length ≤ acc.length + adjAcc.length * M := by
            have h1 : forb.length = acc.length +
                (adjAcc.flatMap fun q => (List.finRange p).filter fun y => R.adj q.2 y).length := by
              simp [forb, List.length_append, List.length_map]
            have h2 : (adjAcc.flatMap fun q => (List.finRange p).filter fun y => R.adj q.2 y).length ≤
                adjAcc.length * M := by
              rw [length_flatMap_eq_sum]
              apply sum_map_le_const
              intro q _
              exact hR_deg q.2
            omega
          have hforb_lt : forb.length < (List.finRange p).length := by
            have hmul : adjAcc.length * M ≤ F.deg v * M := Nat.mul_le_mul_right M hadjAcc_le
            have hmul_comm : F.deg v * M = M * F.deg v := Nat.mul_comm _ _
            have hacc_le : acc.length ≤ t' := by simp only [List.length_cons] at hlen; omega
            rw [List.length_finRange]
            omega
          rcases exists_mem_not_mem_of_length_lt (List.finRange p) forb (List.nodup_finRange p) hforb_lt with
            ⟨y, _, hy_not⟩
          have hy_not_snd : y ∉ acc.map Prod.snd := fun hm =>
            hy_not (List.mem_append_left _ hm)
          have hy_not_adj : ∀ q ∈ acc, F.adj v q.1 = true → R.adj q.2 y = false := by
            intro q hq hfq
            by_cases hbad : R.adj q.2 y = true
            · exfalso
              apply hy_not
              apply List.mem_append_right
              rw [List.mem_flatMap]
              exact ⟨q, List.mem_filter.mpr ⟨hq, hfq⟩, List.mem_filter.mpr ⟨List.mem_finRange y, hbad⟩⟩
            · cases hv_r : R.adj q.2 y <;> simp_all
          have hadj_new : ∀ q ∈ (v, y) :: acc, ∀ q' ∈ (v, y) :: acc,
              F.adj q.1 q'.1 = true → R.adj q.2 q'.2 = false := by
            intro q hq q' hq' hf
            rcases List.mem_cons.mp hq with rfl | hqa <;> rcases List.mem_cons.mp hq' with rfl | hq'a
            · rw [F.loopless] at hf; cases hf
            · rw [R.symm]; exact hy_not_adj q' hq'a hf
            · exact hy_not_adj q hqa (by rw [F.symm]; exact hf)
            · exact hadj q hqa q' hq'a hf
          have hTnd' := (List.nodup_cons.mp hTnd).2
          have hv_nTs := (List.nodup_cons.mp hTnd).1
          have ih' := ih ((v, y) :: acc) hTnd'
            (List.nodup_cons.mpr ⟨hv_not, hnd1⟩)
            (List.nodup_cons.mpr ⟨hy_not_snd, hnd2⟩)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            (fun u hu hm => by
              rcases List.mem_map.mp hm with ⟨⟨a, b⟩, hab, habu⟩
              dsimp at habu
              rcases List.mem_cons.mp hab with h1 | h2
              · have := congrArg Prod.fst h1; dsimp at this; exact hv_nTs (this ▸ (habu ▸ hu))
              · exact hdisj u (List.mem_cons_of_mem _ hu) (List.mem_map.mpr ⟨(a, b), h2, habu⟩))
            (fun u hu => hdeg_T u (List.mem_cons_of_mem _ hu))
            hadj_new
          rcases ih' with ⟨res, hr1, hr2, hrcov, hradj⟩
          refine ⟨res, hr1, hr2, fun u hu => hrcov u ?_, hradj⟩
          rcases hu with ⟨q, hq, hqu⟩ | huT
          · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hqu⟩
          · rcases List.mem_cons.mp huT with rfl | huTs
            · exact Or.inl ⟨(_, y), List.mem_cons_self, rfl⟩
            · exact Or.inr huTs
      have hvs₂_nd : vs₂.Nodup := by
        have hnd_split : (vs₁ ++ vs₂).Nodup := by rw [hsplit]; exact hvs_nd
        exact (List.nodup_append.mp hnd_split).2.1
      have hacc₀_len_eq : acc₀.length + vs₂.length = Nat.succ t' := by
        have : vs₁.length + vs₂.length = vs.length := by rw [← List.length_append, hsplit]
        omega
      have hdisj₀ : ∀ u ∈ vs₂, u ∉ acc₀.map Prod.fst := by
        intro u hu hm
        rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
        have hp1 : p.1 ∈ vs₁ := (hacc₀_mem p hp).1
        have hnd_split : (vs₁ ++ vs₂).Nodup := by rw [hsplit]; exact hvs_nd
        exact (List.nodup_append.mp hnd_split).2.2 p.1 hp1 p.1 hu rfl
      have hadj₀ : ∀ q ∈ acc₀, ∀ q' ∈ acc₀, F.adj q.1 q'.1 = true → R.adj q.2 q'.2 = false := by
        intro q hq q' hq' _
        exact hI.2 q.2 (hacc₀_mem q hq).2 q'.2 (hacc₀_mem q' hq').2
      rcases hextend vs₂ acc₀ hvs₂_nd hacc₀_1 hacc₀_2 hacc₀_len_eq hdisj₀ hvs₂_bound hadj₀ with
        ⟨res, hr1, hr2, hrcov, hradj⟩
      have hfull_cov : ∀ u ∈ List.finRange (Nat.succ t'), ∃ q ∈ res, q.1 = u := by
        intro u _
        apply hrcov u
        have hu_vs := hvs_mem u
        rw [← hsplit, List.mem_append] at hu_vs
        rcases hu_vs with hu1 | hu2
        · exact Or.inl (hacc₀_cov u hu1)
        · exact Or.inr hu2
      rcases list_pairs_to_fun (List.finRange (Nat.succ t')) res hr1 hr2 hfull_cov with
        ⟨f, hfmem, hfinj⟩
      refine ⟨f, fun u v huv => hfinj u (List.mem_finRange u) v (List.mem_finRange v) huv, ?_⟩
      intro u v huv
      exact hradj (u, f u) (hfmem u (List.mem_finRange u)) (v, f v) (hfmem v (List.mem_finRange v)) huv

/-! ## Section 4: Easy `α(R)` Regimes and Single-Host Core Reduction -/

theorem list_to_fin_inj_of_pairs {m p : Nat} [Inhabited (Fin p)]
    (M : List (Fin m × Fin p))
    (h1 : (M.map Prod.fst).Nodup) (h2 : (M.map Prod.snd).Nodup)
    (hcov : ∀ u : Fin m, ∃ q ∈ M, q.1 = u) :
    ∃ f : Fin m → Fin p, Function.Injective f ∧ ∀ u : Fin m, (u, f u) ∈ M := by
  rcases list_pairs_to_fun (List.finRange m) M h1 h2 (fun u _ => hcov u) with ⟨f, hfmem, hfinj⟩
  exact ⟨f, fun u v huv => hfinj u (List.mem_finRange u) v (List.mem_finRange v) huv,
    fun u => hfmem u (List.mem_finRange u)⟩

/-- Case `α(R) ≥ m`: any `m`-vertex graph embeds directly into the clique `I` in `Rᶜ`. -/
theorem embeds_of_indep_ge {m p : Nat} (G : SimpleGraph m) (R : SimpleGraph p)
    (I : List (Fin p)) (hI : R.IsIndep I) (hle : m ≤ I.length) :
    G.EmbedsInCompl R := by
  cases m with
  | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ m' =>
    have hp : 0 < p := by
      have := R.isIndep_length_le hI
      omega
    letI : Inhabited (Fin p) := ⟨⟨0, hp⟩⟩
    rcases fin_inject_of_card_le (List.finRange (Nat.succ m')) I
        (List.nodup_finRange _) hI.1 (by simpa [List.length_finRange] using hle) with
      ⟨pairs, _, h1, h2, hmem, hcov⟩
    rcases list_to_fin_inj_of_pairs pairs h1 h2 (fun u => hcov u (List.mem_finRange u)) with
      ⟨f, hfinj, hfmem⟩
    refine ⟨f, hfinj, fun u v _ => ?_⟩
    exact hI.2 (f u) (hmem _ (hfmem u)).2 (f v) (hmem _ (hfmem v)).2

theorem exists_pair_adj_of_gt_alpha {p : Nat} (R : SimpleGraph p)
    (I : List (Fin p)) (hImax : ∀ S : List (Fin p), R.IsIndep S → S.length ≤ I.length)
    (W : List (Fin p)) (hWnd : W.Nodup) (hWgt : I.length < W.length) :
    ∃ u₁ ∈ W, ∃ u₂ ∈ W, R.adj u₁ u₂ = true := by
  apply Classical.byContradiction
  intro hno
  have hWind : R.IsIndep W := by
    refine ⟨hWnd, fun u₁ hu₁ u₂ hu₂ => ?_⟩
    by_cases hadj : R.adj u₁ u₂ = true
    · exact False.elim (hno ⟨u₁, hu₁, u₂, hu₂, hadj⟩)
    · cases hv : R.adj u₁ u₂ <;> simp_all
  have hle := hImax W hWind
  omega

/-- Case `α(R) = n - 1` (`n ≥ 4`, `2 e(G) < 3 n`): embed a vertex of degree `≤ 2` in `W`
    whose complement-neighborhood in `I` has size `≥ 2`, and the rest into `I`. -/
theorem embeds_of_alpha_eq_pred {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hG : 2 * G.edgeCount < 3 * n) (R : SimpleGraph (2 * n - 1))
    (htf : R.IsTriangleFree) (I : List (Fin (2 * n - 1)))
    (hI : R.IsIndep I) (hImax : ∀ S, R.IsIndep S → S.length ≤ I.length)
    (hIlen : I.length = n - 1) :
    G.EmbedsInCompl R := by
  have hp_pos : 0 < 2 * n - 1 := by omega
  letI : Inhabited (Fin (2 * n - 1)) := ⟨⟨0, hp_pos⟩⟩
  have hfr_ne : List.finRange n ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [List.length_finRange, List.length_nil] at hl
    omega
  have hsum_deg : ((List.finRange n).map G.deg).sum < (List.finRange n).length * 3 := by
    rw [← two_mul_edgeCount_eq_sum_deg, List.length_finRange]
    omega
  rcases list_pigeonhole_lt (List.finRange n) G.deg 3 hfr_ne hsum_deg with ⟨v₀, _, hv₀_deg⟩
  let W := (List.finRange (2 * n - 1)).filter fun x => !(x ∈ I)
  have hWnd : W.Nodup := (List.nodup_finRange _).filter _
  have hWlen : W.length = n := by
    have hpart := filter_add_filter_not (List.finRange (2 * n - 1)) (fun x => decide (x ∈ I))
    have hIeq : ((List.finRange (2 * n - 1)).filter fun x => decide (x ∈ I)).length = I.length := by
      have h1 : ((List.finRange (2 * n - 1)).filter fun x => decide (x ∈ I)).length ≤ I.length :=
        length_le_of_nodup_subset _ _ ((List.nodup_finRange _).filter _)
          (fun x hx => by simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2)
      have h2 : I.length ≤ ((List.finRange (2 * n - 1)).filter fun x => decide (x ∈ I)).length :=
        length_le_of_nodup_subset _ _ hI.1
          (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hx]⟩)
      omega
    have hWeq : W.length = ((List.finRange (2 * n - 1)).filter fun x => !(decide (x ∈ I))).length :=
      filter_length_congr _ _ _ (fun x _ => by simp)
    rw [List.length_finRange] at hpart
    omega
  rcases exists_pair_adj_of_gt_alpha R I hImax W hWnd (by omega) with
    ⟨u₁, hu₁W, u₂, hu₂W, hadj₁₂⟩
  -- Because `R` is triangle-free, `N_R(u₁) ∩ I` and `N_R(u₂) ∩ I` are disjoint!
  let I_non₁ := I.filter fun x => !(R.adj u₁ x)
  let I_non₂ := I.filter fun x => !(R.adj u₂ x)
  have hdisj_I : ∀ x ∈ I, x ∈ I_non₁ ∨ x ∈ I_non₂ := by
    intro x hxI
    by_cases h1 : R.adj u₁ x = true
    · right
      refine List.mem_filter.mpr ⟨hxI, ?_⟩
      have h2 := htf u₂ u₁ x (by rw [R.symm]; exact hadj₁₂) h1
      simp [h2]
    · left
      refine List.mem_filter.mpr ⟨hxI, ?_⟩
      cases hv : R.adj u₁ x <;> simp_all
  have hI_sum : I.length ≤ I_non₁.length + I_non₂.length := by
    calc I.length ≤ (I_non₁ ++ I_non₂).length :=
          length_le_of_nodup_subset I (I_non₁ ++ I_non₂) hI.1 (fun x hx => by
            rcases hdisj_I x hx with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ h)
      _ = I_non₁.length + I_non₂.length := List.length_append
  have hex_u : ∃ u ∈ W, 2 ≤ (I.filter fun x => !(R.adj u x)).length := by
    dsimp only [I_non₁, I_non₂] at hI_sum
    by_cases h1 : 2 ≤ (I.filter fun x => !(R.adj u₁ x)).length
    · exact ⟨u₁, hu₁W, h1⟩
    · exact ⟨u₂, hu₂W, by omega⟩
  rcases hex_u with ⟨u, huW, hu_non⟩
  have hu_nI : u ∉ I := by
    simp only [W, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at huW
    exact huW.2
  let I_good := I.filter fun x => !(R.adj u x)
  let I_bad := I.filter fun x => R.adj u x
  let Nv := (List.finRange n).filter fun x => G.adj v₀ x
  let RestV := (List.finRange n).filter fun x => decide (x ≠ v₀) && !(G.adj v₀ x)
  have hNv_nd : Nv.Nodup := (List.nodup_finRange n).filter _
  have hRestV_nd : RestV.Nodup := (List.nodup_finRange n).filter _
  have hIgood_nd : I_good.Nodup := hI.1.filter _
  have hIbad_nd : I_bad.Nodup := hI.1.filter _
  have hNv_len : Nv.length ≤ 2 := by change G.deg v₀ ≤ 2; omega
  have hIgood_I : I_good.length + I_bad.length = I.length := by
    dsimp only [I_good, I_bad]
    exact (Nat.add_comm _ _).trans (filter_add_filter_not I (fun x => R.adj u x))
  have hV_split : 1 + Nv.length + RestV.length = n := by
    have h1 := filter_add_filter_not (List.finRange n) (fun x => decide (x = v₀))
    have hv₀_one : ((List.finRange n).filter fun x => decide (x = v₀)).length = 1 := by
      have ha : ((List.finRange n).filter fun x => decide (x = v₀)).length ≤ 1 := by
        apply length_le_of_nodup_subset _ [v₀] ((List.nodup_finRange n).filter _)
        intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx; simp [hx.2]
      have hb : 1 ≤ ((List.finRange n).filter fun x => decide (x = v₀)).length := by
        apply length_le_of_nodup_subset [v₀] _ (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
        intro x hx; simp at hx; subst hx; exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
      omega
    have hneq_part := filter_add_filter_not ((List.finRange n).filter fun x => !(decide (x = v₀)))
      (fun x => G.adj v₀ x)
    have hlen_neq : ((List.finRange n).filter fun x => !(decide (x = v₀))).length = n - 1 := by
      rw [List.length_finRange] at h1; omega
    have hfn1 : Nv.length = (((List.finRange n).filter fun x => !(decide (x = v₀))).filter
        fun x => G.adj v₀ x).length := by
      have ha : Nv.length ≤ (((List.finRange n).filter fun x => !(decide (x = v₀))).filter
          fun x => G.adj v₀ x).length := by
        apply length_le_of_nodup_subset _ _ hNv_nd
        intro x hx
        simp only [Nv, List.mem_filter] at hx ⊢
        have hxv : x ≠ v₀ := fun heq => by subst heq; rw [G.loopless] at hx; cases hx.2
        exact ⟨⟨hx.1, by simp [hxv]⟩, hx.2⟩
      have hb : (((List.finRange n).filter fun x => !(decide (x = v₀))).filter
          fun x => G.adj v₀ x).length ≤ Nv.length := by
        apply length_le_of_nodup_subset _ _ (((List.nodup_finRange n).filter _).filter _)
        intro x hx; simp only [List.mem_filter] at hx; exact List.mem_filter.mpr ⟨hx.1.1, hx.2⟩
      omega
    have hfn2 : RestV.length = (((List.finRange n).filter fun x => !(decide (x = v₀))).filter
        fun x => !(G.adj v₀ x)).length := by
      have ha : RestV.length ≤ (((List.finRange n).filter fun x => !(decide (x = v₀))).filter
          fun x => !(G.adj v₀ x)).length := by
        apply length_le_of_nodup_subset _ _ hRestV_nd
        intro x hx; simp only [RestV, List.mem_filter, Bool.and_eq_true] at hx ⊢
        exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
      have hb : (((List.finRange n).filter fun x => !(decide (x = v₀))).filter
          fun x => !(G.adj v₀ x)).length ≤ RestV.length := by
        apply length_le_of_nodup_subset _ _ (((List.nodup_finRange n).filter _).filter _)
        intro x hx
        simp only [List.mem_filter] at hx
        rw [List.mem_filter]
        exact ⟨hx.1.1, by simp [hx.1.2, hx.2]⟩
      omega
    rw [← hfn1, ← hfn2] at hneq_part
    dsimp only [Nv, RestV] at hneq_part ⊢
    omega
  rcases fin_inject_of_card_le Nv I_good hNv_nd hIgood_nd
      (by have : Nv.length ≤ (I.filter fun x => !R.adj u x).length := by omega
          exact this) with
    ⟨M₁, hM₁len, hM₁1, hM₁2, hM₁mem, hM₁cov⟩
  let I_rem := I.filter fun x => !(x ∈ M₁.map Prod.snd)
  have hIrem_nd : I_rem.Nodup := hI.1.filter _
  have hIrem_len : I_rem.length + M₁.length = I.length := by
    have hpart := filter_add_filter_not I (fun x => decide (x ∈ M₁.map Prod.snd))
    have h1 : (I.filter fun x => decide (x ∈ M₁.map Prod.snd)).length = M₁.length := by
      have ha : (I.filter fun x => decide (x ∈ M₁.map Prod.snd)).length ≤ M₁.length := by
        calc _ ≤ (M₁.map Prod.snd).length :=
              length_le_of_nodup_subset _ _ (hI.1.filter _) (fun x hx => by
                simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2)
          _ = M₁.length := List.length_map _
      have hb : (M₁.map Prod.snd).length ≤ (I.filter fun x => decide (x ∈ M₁.map Prod.snd)).length :=
        length_le_of_nodup_subset _ _ hM₁2 (fun y hy => by
          rcases List.mem_map.mp hy with ⟨p, hpM, rfl⟩
          have hpI : p.2 ∈ I := (List.mem_filter.mp (hM₁mem p hpM).2).1
          exact List.mem_filter.mpr ⟨hpI, by simp [hy]⟩)
      rw [List.length_map] at hb
      omega
    have h2 : I_rem.length = (I.filter fun x => !(decide (x ∈ M₁.map Prod.snd))).length :=
      filter_length_congr I _ _ (fun x _ => by simp)
    omega
  rcases fin_inject_of_card_le RestV I_rem hRestV_nd hIrem_nd (by omega) with
    ⟨M₂, hM₂len, hM₂1, hM₂2, hM₂mem, hM₂cov⟩
  let M_all := (v₀, u) :: (M₁ ++ M₂)
  have hMall_1 : (M_all.map Prod.fst).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨p, hp, hpf⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · have := (hM₁mem p hp1).1
        simp only [Nv, List.mem_filter] at this
        rw [hpf, G.loopless] at this
        cases this.2
      · have := (hM₂mem p hp2).1
        simp only [RestV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at this
        dsimp at hpf
        exact this.2.1 hpf
    · rw [List.map_append, List.nodup_append]
      refine ⟨hM₁1, hM₂1, fun a ha b hb heq => ?_⟩
      rcases List.mem_map.mp ha with ⟨p, hp1, rfl⟩
      rcases List.mem_map.mp hb with ⟨q, hq2, rfl⟩
      have hpa := (List.mem_filter.mp (hM₁mem p hp1).1).2
      have hqb := (List.mem_filter.mp (hM₂mem q hq2).1).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hqb
      rw [← heq, hpa] at hqb
      cases hqb.2
  have hMall_2 : (M_all.map Prod.snd).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨p, hp, hps⟩
      dsimp at hps
      rcases List.mem_append.mp hp with hp1 | hp2
      · have := (List.mem_filter.mp (hM₁mem p hp1).2).1
        exact hu_nI (hps ▸ this)
      · have := (List.mem_filter.mp (hM₂mem p hp2).2).1
        exact hu_nI (hps ▸ this)
    · rw [List.map_append, List.nodup_append]
      refine ⟨hM₁2, hM₂2, fun a ha b hb heq => ?_⟩
      rcases List.mem_map.mp hb with ⟨q, hq2, rfl⟩
      have hqrem := (hM₂mem q hq2).2
      simp only [I_rem, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hqrem
      exact hqrem.2 (heq ▸ ha)
  have hMall_cov : ∀ x : Fin n, ∃ q ∈ M_all, q.1 = x := by
    intro x
    by_cases hxv : x = v₀
    · exact ⟨(v₀, u), List.mem_cons_self, hxv.symm⟩
    · by_cases hadj : G.adj v₀ x = true
      · rcases hM₁cov x (List.mem_filter.mpr ⟨List.mem_finRange x, hadj⟩) with ⟨q, hq, hqx⟩
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ hq), hqx⟩
      · have hnot : G.adj v₀ x = false := by cases hv : G.adj v₀ x <;> simp_all
        rcases hM₂cov x (List.mem_filter.mpr ⟨List.mem_finRange x,
          by simp [hxv, hnot]⟩) with ⟨q, hq, hqx⟩
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_right _ hq), hqx⟩
  rcases list_to_fin_inj_of_pairs M_all hMall_1 hMall_2 hMall_cov with ⟨f, hfinj, hfmem⟩
  refine ⟨f, hfinj, fun a b hab => ?_⟩
  have hfa := hfmem a
  have hfb := hfmem b
  by_cases hav : a = v₀
  · have hbv : b ≠ v₀ := fun heq => by rw [hav, heq, G.loopless] at hab; cases hab
    rcases List.mem_cons.mp hfa with ha0 | ha12
    · have hf_v0 : f a = u := by have := congrArg Prod.snd ha0; dsimp at this; exact this
      rcases List.mem_cons.mp hfb with hb0 | hb12
      · exfalso; have h1 := congrArg Prod.fst hb0; dsimp at h1; exact hbv h1
      · rcases List.mem_append.mp hb12 with hb1 | hb2
        · have hb_good := (hM₁mem (b, f b) hb1).2
          simp only [I_good, List.mem_filter, Bool.not_eq_true'] at hb_good
          rw [hf_v0]
          exact hb_good.2
        · exfalso
          have hb_rest := (hM₂mem (b, f b) hb2).1
          simp only [RestV, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hb_rest
          rw [← hav, hab] at hb_rest
          cases hb_rest.2.2
    · exfalso
      rcases List.mem_append.mp ha12 with ha1 | ha2
      · have := (hM₁mem (a, f a) ha1).1
        simp only [Nv, List.mem_filter] at this
        rw [← hav, G.loopless] at this
        cases this.2
      · have := (hM₂mem (a, f a) ha2).1
        simp only [RestV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.2.1 hav
  · by_cases hbv : b = v₀
    · rw [R.symm]
      have hba : G.adj b a = true := by rw [G.symm]; exact hab
      rcases List.mem_cons.mp hfb with hb0 | hb12
      · have hf_v0 : f b = u := by have := congrArg Prod.snd hb0; dsimp at this; exact this
        rcases List.mem_cons.mp hfa with ha0 | ha12
        · exfalso; have h1 := congrArg Prod.fst ha0; dsimp at h1; exact hav h1
        · rcases List.mem_append.mp ha12 with ha1 | ha2
          · have ha_good := (hM₁mem (a, f a) ha1).2
            simp only [I_good, List.mem_filter, Bool.not_eq_true'] at ha_good
            rw [hf_v0]
            exact ha_good.2
          · exfalso
            have ha_rest := (hM₂mem (a, f a) ha2).1
            simp only [RestV, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at ha_rest
            rw [← hbv, hba] at ha_rest
            cases ha_rest.2.2
      · exfalso
        rcases List.mem_append.mp hb12 with hb1 | hb2
        · have := (hM₁mem (b, f b) hb1).1
          simp only [Nv, List.mem_filter] at this
          rw [← hbv, G.loopless] at this
          cases this.2
        · have := (hM₂mem (b, f b) hb2).1
          simp only [RestV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.2.1 hbv
    · have mem_in_I : ∀ (x : Fin n), x ≠ v₀ → f x ∈ I := by
        intro x hxv
        have hfx := hfmem x
        rcases List.mem_cons.mp hfx with hx0 | hx12
        · exfalso; have h1 := congrArg Prod.fst hx0; dsimp at h1; exact hxv h1
        · rcases List.mem_append.mp hx12 with hx1 | hx2
          · exact (List.mem_filter.mp (hM₁mem _ hx1).2).1
          · exact (List.mem_filter.mp (hM₂mem _ hx2).2).1
      exact hI.2 (f a) (mem_in_I a hav) (f b) (mem_in_I b hbv)

/-! ### Graph Relabeling (Vertex Swap), Leaf Stripping, and Adjacent Degree-2 Contraction -/

def swapFin {m : Nat} (a b x : Fin m) : Fin m :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol {m : Nat} (a b x : Fin m) : swapFin a b (swapFin a b x) = x := by
  dsimp [swapFin]
  by_cases hxa : x = a
  · by_cases hab : a = b
    · simp [hxa, hab]
    · have hba : b ≠ a := fun h => hab h.symm
      simp [hxa, hba]
  · by_cases hxb : x = b
    · simp [hxb]
    · simp [hxa, hxb]

theorem swapFin_inj {m : Nat} (a b : Fin m) : Function.Injective (swapFin a b) := by
  intro x y hxy
  have := congrArg (swapFin a b) hxy
  simpa [swapFin_invol] using this

theorem sum_map_finRange_invol {m : Nat} (g : Fin m → Fin m)
    (hinvol : ∀ x, g (g x) = x) (f : Fin m → Nat) :
    ((List.finRange m).map fun x => f (g x)).sum = ((List.finRange m).map f).sum := by
  have hnd_g : ((List.finRange m).map g).Nodup := by
    have hinj : Function.Injective g := fun x y hxy => by
      have := congrArg g hxy; simpa [hinvol] using this
    clear hinvol
    have : ∀ (L : List (Fin m)), L.Nodup → (L.map g).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons z zs ih =>
        have hnd := List.nodup_cons.mp hL
        refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨w, hw, hwg⟩
        exact hnd.1 ((hinj hwg) ▸ hw)
    exact this _ (List.nodup_finRange m)
  have hcomp : ((List.finRange m).map fun x => f (g x)) = ((List.finRange m).map g).map f := by
    rw [List.map_map]; rfl
  have hle1 : ((List.finRange m).map fun x => f (g x)).sum ≤ ((List.finRange m).map f).sum := by
    rw [hcomp]
    exact nodup_sublist_sum_le f ((List.finRange m).map g) (List.finRange m) hnd_g
      (fun y _ => List.mem_finRange y)
  have hle2 : ((List.finRange m).map f).sum ≤ ((List.finRange m).map fun x => f (g x)).sum := by
    rw [hcomp]
    exact nodup_sublist_sum_le f (List.finRange m) ((List.finRange m).map g) (List.nodup_finRange m)
      (fun y _ => List.mem_map.mpr ⟨g y, List.mem_finRange _, hinvol y⟩)
  omega

def SimpleGraph.swapGraph {m : Nat} (G : SimpleGraph m) (a b : Fin m) : SimpleGraph m where
  adj u v := G.adj (swapFin a b u) (swapFin a b v)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

theorem SimpleGraph.swapGraph_deg {m : Nat} (G : SimpleGraph m) (a b u : Fin m) :
    (G.swapGraph a b).deg u = G.deg (swapFin a b u) := by
  unfold SimpleGraph.deg
  have h1 : ((List.finRange m).filter fun v => (G.swapGraph a b).adj u v).length =
      ((List.finRange m).map fun v => if G.adj (swapFin a b u) (swapFin a b v) then 1 else 0).sum := by
    exact filter_length_eq_sum_ite _ _
  have h2 : ((List.finRange m).filter fun v => G.adj (swapFin a b u) v).length =
      ((List.finRange m).map fun v => if G.adj (swapFin a b u) v then 1 else 0).sum := by
    exact filter_length_eq_sum_ite _ _
  rw [h1, h2]
  exact sum_map_finRange_invol (swapFin a b) (swapFin_invol a b)
    (fun v => if G.adj (swapFin a b u) v then 1 else 0)

theorem SimpleGraph.swapGraph_edgeCount {m : Nat} (G : SimpleGraph m) (a b : Fin m) :
    (G.swapGraph a b).edgeCount = G.edgeCount := by
  have h1 := two_mul_edgeCount_eq_sum_deg (G.swapGraph a b)
  have h2 := two_mul_edgeCount_eq_sum_deg G
  have hs : ((List.finRange m).map (G.swapGraph a b).deg).sum = ((List.finRange m).map G.deg).sum := by
    calc ((List.finRange m).map (G.swapGraph a b).deg).sum
        = ((List.finRange m).map fun u => G.deg (swapFin a b u)).sum := by
          congr 1; apply List.map_congr_left; intro u _; exact G.swapGraph_deg a b u
      _ = ((List.finRange m).map G.deg).sum :=
          sum_map_finRange_invol (swapFin a b) (swapFin_invol a b) G.deg
  omega

theorem SimpleGraph.swapGraph_connected {m : Nat} (G : SimpleGraph m) (a b : Fin m)
    (hc : G.IsConnected) : (G.swapGraph a b).IsConnected := by
  refine ⟨hc.1, fun u v => ?_⟩
  have hr : ∀ x y : Fin m, Reachable G x y →
      Reachable (G.swapGraph a b) (swapFin a b x) (swapFin a b y) := by
    intro x y h
    induction h with
    | refl => exact Reachable.refl _
    | step _ he ih =>
      refine Reachable.step ih ?_
      change G.adj (swapFin a b (swapFin a b _)) (swapFin a b (swapFin a b _)) = true
      rw [swapFin_invol, swapFin_invol]
      exact he
  simpa [swapFin_invol] using hr (swapFin a b u) (swapFin a b v) (hc.2 _ _)

theorem SimpleGraph.swapGraph_embeds {m p : Nat} (G : SimpleGraph m) (R : SimpleGraph p)
    (a b : Fin m) (hemb : (G.swapGraph a b).EmbedsInCompl R) :
    G.EmbedsInCompl R := by
  rcases hemb with ⟨f, hinj, hmaps⟩
  refine ⟨fun u => f (swapFin a b u), fun u v huv => swapFin_inj a b (hinj huv), ?_⟩
  intro u v huv
  apply hmaps
  change G.adj (swapFin a b (swapFin a b u)) (swapFin a b (swapFin a b v)) = true
  rw [swapFin_invol, swapFin_invol]
  exact huv

/-! ### Section 4b: Leaf Stripping, Adjacent Degree-2 Contraction, and `reduce_to_core` -/

theorem sum_finRange_succ (m : Nat) (f : Fin (m + 1) → Nat) :
    ((List.finRange (m + 1)).map f).sum =
    ((List.finRange m).map fun i => f i.castSucc).sum + f ⟨m, Nat.lt_succ_self m⟩ := by
  let L := ⟨m, Nat.lt_succ_self m⟩ :: (List.finRange m).map Fin.castSucc
  have hL_nd : L.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨i, _, hi⟩
      have hv := congrArg Fin.val hi
      have hlt := i.isLt
      simp at hv
      omega
    · clear L
      have : ∀ (K : List (Fin m)), K.Nodup → (K.map Fin.castSucc).Nodup := by
        intro K hK
        induction K with
        | nil => simp
        | cons a as ih =>
          have hnd := List.nodup_cons.mp hK
          refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
          have heq : b = a := Fin.ext (by simpa using congrArg Fin.val hba)
          exact hnd.1 (heq ▸ hb)
      exact this _ (List.nodup_finRange m)
  have h1 : ((List.finRange (m + 1)).map f).sum ≤ (L.map f).sum := by
    apply nodup_sublist_sum_le f (List.finRange (m + 1)) L (List.nodup_finRange _)
    intro x _
    by_cases hxm : x.val < m
    · apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨⟨x.val, hxm⟩, List.mem_finRange _, Fin.ext rfl⟩
    · have hxlt := x.isLt
      have : x = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
      subst this
      exact List.mem_cons_self
  have h2 : (L.map f).sum ≤ ((List.finRange (m + 1)).map f).sum :=
    nodup_sublist_sum_le f L (List.finRange (m + 1)) hL_nd (fun y _ => List.mem_finRange y)
  have hL_sum : (L.map f).sum =
      ((List.finRange m).map fun i => f i.castSucc).sum + f ⟨m, Nat.lt_succ_self m⟩ := by
    simp only [L, List.map_cons, List.sum_cons, List.map_map]
    have hcomp : ((List.finRange m).map (f ∘ Fin.castSucc)) =
        (List.finRange m).map fun i => f i.castSucc := by rfl
    rw [hcomp]
    omega
  omega

/-- Delete the last vertex `⟨m, Nat.lt_succ_self m⟩` from `SimpleGraph (m + 1)`. -/
def delLast {m : Nat} (G : SimpleGraph (m + 1)) : SimpleGraph m where
  adj u v := G.adj u.castSucc v.castSucc
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

theorem delLast_deg_rel {m : Nat} (G : SimpleGraph (m + 1)) (u : Fin m) :
    G.deg u.castSucc =
    (delLast G).deg u + (if G.adj u.castSucc ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) := by
  unfold SimpleGraph.deg
  rw [filter_length_eq_sum_ite, filter_length_eq_sum_ite]
  rw [sum_finRange_succ m (fun v => if G.adj u.castSucc v then 1 else 0)]
  rfl

theorem delLast_edgeCount {m : Nat} (G : SimpleGraph (m + 1))
    (hdeg : G.deg ⟨m, Nat.lt_succ_self m⟩ = 1) :
    (delLast G).edgeCount + 1 = G.edgeCount := by
  have hG := two_mul_edgeCount_eq_sum_deg G
  have hD := two_mul_edgeCount_eq_sum_deg (delLast G)
  have hs : ((List.finRange (m + 1)).map G.deg).sum =
      ((List.finRange m).map fun u => G.deg u.castSucc).sum + G.deg ⟨m, Nat.lt_succ_self m⟩ :=
    sum_finRange_succ m G.deg
  have hsplit : ((List.finRange m).map fun u => G.deg u.castSucc).sum =
      ((List.finRange m).map (delLast G).deg).sum +
      ((List.finRange m).map fun u => if G.adj u.castSucc ⟨m, Nat.lt_succ_self m⟩ then 1 else 0).sum := by
    rw [← sum_map_add]
    congr 1; apply List.map_congr_left; intro u _; exact delLast_deg_rel G u
  have hlast_deg : G.deg ⟨m, Nat.lt_succ_self m⟩ =
      ((List.finRange m).map fun u => if G.adj u.castSucc ⟨m, Nat.lt_succ_self m⟩ then 1 else 0).sum := by
    unfold SimpleGraph.deg
    rw [filter_length_eq_sum_ite, sum_finRange_succ m (fun v => if G.adj ⟨m, Nat.lt_succ_self m⟩ v then 1 else 0)]
    have hloop : G.adj ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ = false := G.loopless _
    simp only [hloop, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    congr 1; apply List.map_congr_left; intro u _; rw [G.symm]
  omega

theorem unique_nbr_of_deg_one {m : Nat} (G : SimpleGraph (m + 1))
    (hdeg : G.deg ⟨m, Nat.lt_succ_self m⟩ = 1) :
    ∃ x₀ : Fin m, G.adj ⟨m, Nat.lt_succ_self m⟩ x₀.castSucc = true ∧
      ∀ y : Fin (m + 1), G.adj ⟨m, Nat.lt_succ_self m⟩ y = true → y = x₀.castSucc := by
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let N := (List.finRange (m + 1)).filter fun y => G.adj last y
  have hN_len : N.length = 1 := hdeg
  have hN_nd : N.Nodup := (List.nodup_finRange _).filter _
  have hN_ne : N ≠ [] := by intro h; rw [h] at hN_len; simp at hN_len
  rcases List.exists_mem_of_ne_nil N hN_ne with ⟨x, hxN⟩
  have hx_mem := List.mem_filter.mp hxN
  have hx_ne : x ≠ last := fun heq => by subst heq; rw [G.loopless] at hx_mem; cases hx_mem.2
  have hx_lt : x.val < m := by
    have h1 := x.isLt
    have h2 : x.val ≠ m := fun heq => hx_ne (Fin.ext heq)
    omega
  let x₀ : Fin m := ⟨x.val, hx_lt⟩
  have hxeq : x₀.castSucc = x := Fin.ext rfl
  refine ⟨x₀, hxeq ▸ hx_mem.2, fun y hy => ?_⟩
  by_cases hyx : y = x
  · exact hyx.trans hxeq.symm
  · exfalso
    have hyN : y ∈ N := List.mem_filter.mpr ⟨List.mem_finRange y, hy⟩
    have hsub := length_le_of_nodup_subset [x, y] N
      (List.nodup_cons.mpr ⟨fun h => by rw [List.mem_singleton] at h; exact hyx h.symm,
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
    simp only [List.length_cons, List.length_nil] at hsub
    omega

theorem delLast_connected {m : Nat} (G : SimpleGraph (m + 1)) (hm : 1 ≤ m)
    (hc : G.IsConnected) (hdeg : G.deg ⟨m, Nat.lt_succ_self m⟩ = 1) :
    (delLast G).IsConnected := by
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  rcases unique_nbr_of_deg_one G hdeg with ⟨x₀, _, hx₀_uniq⟩
  refine ⟨by omega, fun u v => ?_⟩
  have hreach : ∀ c : Fin (m + 1), Reachable G u.castSucc c →
      (c = last → Reachable (delLast G) u x₀) ∧
      (∀ c' : Fin m, c = c'.castSucc → Reachable (delLast G) u c') := by
    intro c hr
    induction hr with
    | refl =>
      refine ⟨fun h => ?_, fun c' hc' => ?_⟩
      · have hval := congrArg Fin.val h; have := u.isLt; simp [last] at hval; omega
      · have hce : u = c' := Fin.ext (by simpa using congrArg Fin.val hc')
        subst hce; exact Reachable.refl _
    | @step b c _ he ih =>
      refine ⟨fun hcl => ?_, fun c' hcc => ?_⟩
      · subst hcl
        have hb_adj : G.adj last b = true := by rw [G.symm]; exact he
        have hb_eq : b = x₀.castSucc := hx₀_uniq b hb_adj
        exact ih.2 x₀ hb_eq
      · subst hcc
        by_cases hbl : b = last
        · have hlc : G.adj last c'.castSucc = true := hbl ▸ he
          have hc_eq : c'.castSucc = x₀.castSucc := hx₀_uniq c'.castSucc hlc
          have heq : c' = x₀ := Fin.ext (by simpa using congrArg Fin.val hc_eq)
          rw [heq]
          exact ih.1 hbl
        · have hb_lt : b.val < m := by
            have := b.isLt; have hne : b.val ≠ m := fun h => hbl (Fin.ext h); omega
          let b' : Fin m := ⟨b.val, hb_lt⟩
          have hbe : b = b'.castSucc := Fin.ext rfl
          refine Reachable.step (ih.2 b' hbe) ?_
          change G.adj b'.castSucc c'.castSucc = true
          rw [← hbe]
          exact he
  exact (hreach v.castSucc (hc.2 u.castSucc v.castSucc)).2 v rfl

theorem delLast_lift {m n : Nat} (G : SimpleGraph (m + 1))
    (hdeg : G.deg ⟨m, Nat.lt_succ_self m⟩ = 1) (hmn : m + 1 ≤ n)
    (R : SimpleGraph (2 * n - 1)) (hdegR : ∀ y : Fin (2 * n - 1), R.deg y ≤ n - 2)
    (hemb : (delLast G).EmbedsInCompl R) :
    G.EmbedsInCompl R := by
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  rcases unique_nbr_of_deg_one G hdeg with ⟨x₀, _, hx₀_uniq⟩
  rcases hemb with ⟨φ, hφ_inj, hφ_maps⟩
  let S := (List.finRange m).map φ
  let N_ax := (List.finRange (2 * n - 1)).filter fun y => R.adj (φ x₀) y
  let forb := S ++ N_ax
  have hforb_lt : forb.length < (List.finRange (2 * n - 1)).length := by
    have hS : S.length = m := by simp [S, List.length_finRange]
    have hN : N_ax.length ≤ n - 2 := hdegR (φ x₀)
    have hlen : forb.length = S.length + N_ax.length := List.length_append
    rw [List.length_finRange]
    omega
  rcases exists_mem_not_mem_of_length_lt (List.finRange (2 * n - 1)) forb
      (List.nodup_finRange _) hforb_lt with ⟨z, _, hz_not⟩
  have hz_nS : ∀ i : Fin m, φ i ≠ z := fun i heq =>
    hz_not (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, heq⟩))
  have hz_nAdj : R.adj (φ x₀) z = false := by
    by_cases hbad : R.adj (φ x₀) z = true
    · exfalso; exact hz_not (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange z, hbad⟩))
    · cases hv : R.adj (φ x₀) z <;> simp_all
  let ψ : Fin (m + 1) → Fin (2 * n - 1) := fun x =>
    if hx : x.val < m then φ ⟨x.val, hx⟩ else z
  refine ⟨ψ, ?_, ?_⟩
  · intro u v huv
    dsimp [ψ] at huv
    split at huv <;> split at huv
    · next hu hv =>
      have := hφ_inj huv
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · next hu _ => exact absurd huv (hz_nS _)
    · next _ hv => exact absurd huv.symm (hz_nS _)
    · next hu hv =>
      have := u.isLt; have := v.isLt
      exact Fin.ext (by omega)
  · intro u v huv
    dsimp [ψ]
    split <;> split
    · next hu hv =>
      apply hφ_maps ⟨u.val, hu⟩ ⟨v.val, hv⟩
      exact huv
    · next hu hv =>
      have hvl : v = last := Fin.ext (by have := v.isLt; dsimp [last]; omega)
      have hlu : G.adj last u = true := by rw [G.symm, ← hvl]; exact huv
      have hu_eq : u = x₀.castSucc := hx₀_uniq u hlu
      have hu_idx : (⟨u.val, hu⟩ : Fin m) = x₀ := Fin.ext (by simpa using congrArg Fin.val hu_eq)
      rw [hu_idx]
      exact hz_nAdj
    · next hu hv =>
      have hul : u = last := Fin.ext (by have := u.isLt; dsimp [last]; omega)
      have hlv : G.adj last v = true := hul ▸ huv
      have hv_eq : v = x₀.castSucc := hx₀_uniq v hlv
      have hv_idx : (⟨v.val, hv⟩ : Fin m) = x₀ := Fin.ext (by simpa using congrArg Fin.val hv_eq)
      rw [hv_idx, R.symm]
      exact hz_nAdj
    · next hu hv =>
      have hul : u = last := Fin.ext (by have := u.isLt; dsimp [last]; omega)
      have hvl : v = last := Fin.ext (by have := v.isLt; dsimp [last]; omega)
      rw [hul, hvl, G.loopless] at huv
      cases huv

/-- Contract adjacent edge `{⟨m, _⟩, ⟨m + 1, _⟩}` in `SimpleGraph (m + 2)` into vertex `⟨m, _⟩`
    of `SimpleGraph (m + 1)`. Handles both `x ≠ y` and `x = y` (triangles) uniformly! -/
def contractLast {m : Nat} (G : SimpleGraph (m + 2)) : SimpleGraph (m + 1) where
  adj u v :=
    if hu : u.val < m then
      if hv : v.val < m then
        G.adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      else
        G.adj ⟨u.val, by omega⟩ ⟨m, by omega⟩ || G.adj ⟨u.val, by omega⟩ ⟨m + 1, by omega⟩
    else
      if hv : v.val < m then
        G.adj ⟨m, by omega⟩ ⟨v.val, by omega⟩ || G.adj ⟨m + 1, by omega⟩ ⟨v.val, by omega⟩
      else
        false
  symm u v := by
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · simp only [hu, hv, dite_true]; exact G.symm _ _
    · simp only [hu, hv, dite_true, dite_false]
      rw [G.symm ⟨u.val, by omega⟩ ⟨m, by omega⟩, G.symm ⟨u.val, by omega⟩ ⟨m + 1, by omega⟩]
    · simp only [hu, hv, dite_true, dite_false]
      rw [G.symm ⟨m, by omega⟩ ⟨v.val, by omega⟩, G.symm ⟨m + 1, by omega⟩ ⟨v.val, by omega⟩]
    · simp only [hu, hv, dite_false]
  loopless u := by
    by_cases hu : u.val < m
    · simp only [hu, dite_true]; exact G.loopless _
    · simp only [hu, dite_false]

theorem contractLast_connected {m : Nat} (G : SimpleGraph (m + 2)) (hc : G.IsConnected) :
    (contractLast G).IsConnected := by
  let proj : Fin (m + 2) → Fin (m + 1) := fun x =>
    if hx : x.val < m then ⟨x.val, by omega⟩ else ⟨m, Nat.lt_succ_self m⟩
  have hreach : ∀ a b : Fin (m + 2), Reachable G a b →
      Reachable (contractLast G) (proj a) (proj b) := by
    intro a b hr
    induction hr with
    | refl => exact Reachable.refl _
    | @step y z _ hyz ih =>
      by_cases hy : y.val < m <;> by_cases hz : z.val < m
      · refine Reachable.step ih ?_
        change (contractLast G).adj (proj y) (proj z) = true
        simp only [proj, hy, hz, ↓reduceDIte, contractLast]
        exact hyz
      · refine Reachable.step ih ?_
        change (contractLast G).adj (proj y) (proj z) = true
        simp only [proj, hy, hz, ↓reduceDIte, contractLast, Nat.lt_irrefl, Bool.or_eq_true]
        have hz_lt := z.isLt
        have hzv : z.val = m ∨ z.val = m + 1 := by omega
        rcases hzv with hzm | hz1
        · left; have hze : z = ⟨m, by omega⟩ := Fin.ext hzm; rw [← hze]; exact hyz
        · right; have hze : z = ⟨m + 1, by omega⟩ := Fin.ext hz1; rw [← hze]; exact hyz
      · refine Reachable.step ih ?_
        change (contractLast G).adj (proj y) (proj z) = true
        simp only [proj, hy, hz, ↓reduceDIte, contractLast, Nat.lt_irrefl, Bool.or_eq_true]
        have hy_lt := y.isLt
        have hyv : y.val = m ∨ y.val = m + 1 := by omega
        rcases hyv with hym | hy1
        · left; have hye : y = ⟨m, by omega⟩ := Fin.ext hym; rw [← hye]; exact hyz
        · right; have hye : y = ⟨m + 1, by omega⟩ := Fin.ext hy1; rw [← hye]; exact hyz
      · have hpeq : proj y = proj z := by simp [proj, hy, hz]
        rwa [← hpeq]
  refine ⟨by omega, fun u v => ?_⟩
  let u' : Fin (m + 2) := ⟨u.val, by omega⟩
  let v' : Fin (m + 2) := ⟨v.val, by omega⟩
  have hpu : proj u' = u := by
    dsimp [proj, u']
    split
    · rfl
    · have := u.isLt; exact Fin.ext (by dsimp at *; omega)
  have hpv : proj v' = v := by
    dsimp [proj, v']
    split
    · rfl
    · have := v.isLt; exact Fin.ext (by dsimp at *; omega)
  simpa [hpu, hpv] using hreach u' v' (hc.2 u' v')

theorem contractLast_edgeCount {m : Nat} (G : SimpleGraph (m + 2))
    (hadj : G.adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ = true) :
    (contractLast G).edgeCount + 1 ≤ G.edgeCount := by
  -- Expand both `edgeCount` sums via `sum_finRange_succ`
  let fC (u v : Fin (m + 1)) : Nat := if decide (u.val < v.val) && (contractLast G).adj u v then 1 else 0
  let fG (u v : Fin (m + 2)) : Nat := if decide (u.val < v.val) && G.adj u v then 1 else 0
  have hC : (contractLast G).edgeCount =
      ((List.finRange m).map fun u =>
        ((List.finRange m).map fun v => fC u.castSucc v.castSucc).sum + fC u.castSucc ⟨m, Nat.lt_succ_self m⟩).sum := by
    unfold SimpleGraph.edgeCount
    have hstep1 : ∀ u : Fin (m + 1),
        ((List.finRange (m + 1)).filter fun v => decide (u.val < v.val) && (contractLast G).adj u v).length =
        ((List.finRange (m + 1)).map fun v => fC u v).sum := fun u => filter_length_eq_sum_ite _ _
    rw [show ((List.finRange (m + 1)).map fun u =>
        ((List.finRange (m + 1)).filter fun v => decide (u.val < v.val) && (contractLast G).adj u v).length).sum =
        ((List.finRange (m + 1)).map fun u => ((List.finRange (m + 1)).map fun v => fC u v).sum).sum from
      congrArg List.sum (List.map_congr_left fun u _ => hstep1 u)]
    rw [sum_finRange_succ m (fun u => ((List.finRange (m + 1)).map fun v => fC u v).sum)]
    have hlast0 : ((List.finRange (m + 1)).map fun v => fC ⟨m, Nat.lt_succ_self m⟩ v).sum = 0 := by
      calc _ = ((List.finRange (m + 1)).map fun _ => 0).sum := by
            congr 1; apply List.map_congr_left; intro v _
            have hnv : ¬ (m < v.val) := by have := v.isLt; omega
            simp [fC, hnv]
        _ = 0 := by simp [sum_map_const]
    rw [hlast0, Nat.add_zero]
    congr 1; apply List.map_congr_left; intro u _
    exact sum_finRange_succ m (fC u.castSucc)
  have hG : G.edgeCount =
      ((List.finRange m).map fun u =>
        ((List.finRange m).map fun v => fG ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).sum +
        (fG ⟨u.val, by omega⟩ ⟨m, by omega⟩ + fG ⟨u.val, by omega⟩ ⟨m + 1, by omega⟩)).sum +
      (((List.finRange (m + 2)).map fun v => fG ⟨m, by omega⟩ v).sum +
       ((List.finRange (m + 2)).map fun v => fG ⟨m + 1, by omega⟩ v).sum) := by
    unfold SimpleGraph.edgeCount
    have hstep1 : ∀ u : Fin (m + 2),
        ((List.finRange (m + 2)).filter fun v => decide (u.val < v.val) && G.adj u v).length =
        ((List.finRange (m + 2)).map fun v => fG u v).sum := fun u => filter_length_eq_sum_ite _ _
    rw [show ((List.finRange (m + 2)).map fun u =>
        ((List.finRange (m + 2)).filter fun v => decide (u.val < v.val) && G.adj u v).length).sum =
        ((List.finRange (m + 2)).map fun u => ((List.finRange (m + 2)).map fun v => fG u v).sum).sum from
      congrArg List.sum (List.map_congr_left fun u _ => hstep1 u)]
    rw [sum_finRange_succ (m + 1) (fun u => ((List.finRange (m + 2)).map fun v => fG u v).sum)]
    rw [sum_finRange_succ m (fun u => ((List.finRange (m + 2)).map fun v => fG u.castSucc v).sum)]
    have heq_in : ((List.finRange m).map fun u =>
        ((List.finRange (m + 2)).map fun v => fG (u.castSucc).castSucc v).sum).sum =
        ((List.finRange m).map fun u =>
          ((List.finRange m).map fun v => fG ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).sum +
          (fG ⟨u.val, by omega⟩ ⟨m, by omega⟩ + fG ⟨u.val, by omega⟩ ⟨m + 1, by omega⟩)).sum := by
      congr 1; apply List.map_congr_left; intro u _
      rw [sum_finRange_succ (m + 1) (fG (u.castSucc).castSucc)]
      rw [sum_finRange_succ m (fun v => fG (u.castSucc).castSucc v.castSucc)]
      have hcastu : (u.castSucc).castSucc = (⟨u.val, by omega⟩ : Fin (m + 2)) := Fin.ext rfl
      have hcastm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc = (⟨m, by omega⟩ : Fin (m + 2)) :=
        Fin.ext rfl
      have hcastl : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext rfl
      rw [hcastu, hcastm, hcastl]
      have hmaps : ((List.finRange m).map fun v => fG ⟨u.val, by omega⟩ (v.castSucc).castSucc) =
          (List.finRange m).map fun v => fG ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ := rfl
      rw [hmaps]
      omega
    have hcm_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc = (⟨m, by omega⟩ : Fin (m + 2)) :=
      Fin.ext rfl
    have hcl_eq : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
      Fin.ext rfl
    rw [heq_in, hcm_eq, hcl_eq]
    omega
  have h1_edge : 1 ≤ ((List.finRange (m + 2)).map fun v => fG ⟨m, by omega⟩ v).sum := by
    rw [sum_finRange_succ (m + 1) (fG ⟨m, by omega⟩)]
    have hval : fG ⟨m, by omega⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = 1 := by
      simp [fG, hadj]
    omega
  have hpt_le : ((List.finRange m).map fun u =>
      ((List.finRange m).map fun v => fC u.castSucc v.castSucc).sum + fC u.castSucc ⟨m, Nat.lt_succ_self m⟩).sum ≤
      ((List.finRange m).map fun u =>
        ((List.finRange m).map fun v => fG ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).sum +
        (fG ⟨u.val, by omega⟩ ⟨m, by omega⟩ + fG ⟨u.val, by omega⟩ ⟨m + 1, by omega⟩)).sum := by
    apply sum_map_le
    intro u _
    have hmain : ((List.finRange m).map fun v => fC u.castSucc v.castSucc).sum =
        ((List.finRange m).map fun v => fG ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).sum := by
      congr 1; apply List.map_congr_left; intro v _
      simp [fC, fG, contractLast, u.isLt, v.isLt]
    have htail : fC u.castSucc ⟨m, Nat.lt_succ_self m⟩ ≤
        fG ⟨u.val, by omega⟩ ⟨m, by omega⟩ + fG ⟨u.val, by omega⟩ ⟨m + 1, by omega⟩ := by
      have hum : u.val < m := u.isLt
      have hu1 : u.val < m + 1 := by omega
      simp [fC, fG, contractLast, hum, hu1, Nat.lt_irrefl]
      cases G.adj ⟨u.val, by omega⟩ ⟨m, by omega⟩ <;>
        cases G.adj ⟨u.val, by omega⟩ ⟨m + 1, by omega⟩ <;> simp
    omega
  omega

theorem other_nbr_of_deg_two {m : Nat} (G : SimpleGraph (m + 2))
    (v w_nbr : Fin (m + 2)) (hv_ge : m ≤ v.val) (hw_ge : m ≤ w_nbr.val)
    (hvw : G.adj v w_nbr = true) (hdeg : G.deg v = 2) :
    ∃ x₀ : Fin m, G.adj v ⟨x₀.val, by omega⟩ = true ∧
      ∀ z : Fin m, G.adj v ⟨z.val, by omega⟩ = true → z = x₀ := by
  let N := (List.finRange (m + 2)).filter fun y => G.adj v y
  have hN_len : N.length = 2 := hdeg
  have hN_nd : N.Nodup := (List.nodup_finRange _).filter _
  have hwN : w_nbr ∈ N := List.mem_filter.mpr ⟨List.mem_finRange _, hvw⟩
  let N' := N.erase w_nbr
  have hN'_len : N'.length = 1 := by
    have := length_erase_of_mem hwN
    dsimp only [N']
    omega
  have hN'_ne : N' ≠ [] := by intro h; rw [h] at hN'_len; simp at hN'_len
  rcases List.exists_mem_of_ne_nil N' hN'_ne with ⟨x, hxN'⟩
  have hxN : x ∈ N := List.mem_of_mem_erase hxN'
  have hx_ne_w : x ≠ w_nbr := fun heq => notMem_erase_of_nodup hN_nd (heq ▸ hxN')
  have hx_ne_v : x ≠ v := fun heq => by
    subst heq
    have := (List.mem_filter.mp hxN).2
    rw [G.loopless] at this; cases this
  have hvw_ne : v ≠ w_nbr := fun heq => by subst heq; rw [G.loopless] at hvw; cases hvw
  have hx_lt : x.val < m := by
    have := x.isLt; have := v.isLt; have := w_nbr.isLt
    have hx_nv : x.val ≠ v.val := fun h => hx_ne_v (Fin.ext h)
    have hx_nw : x.val ≠ w_nbr.val := fun h => hx_ne_w (Fin.ext h)
    have hvw_nv : v.val ≠ w_nbr.val := fun h => hvw_ne (Fin.ext h)
    omega
  let x₀ : Fin m := ⟨x.val, hx_lt⟩
  refine ⟨x₀, (List.mem_filter.mp hxN).2, fun z hz => ?_⟩
  let z' : Fin (m + 2) := ⟨z.val, by omega⟩
  have hzN : z' ∈ N := List.mem_filter.mpr ⟨List.mem_finRange z', hz⟩
  have hz_ne_w : z' ≠ w_nbr := fun h => by have hv := congrArg Fin.val h; simp [z'] at hv; omega
  have hzN' : z' ∈ N' := mem_erase_of_ne hzN hz_ne_w
  by_cases hzx : z' = x
  · exact Fin.ext (by simpa using congrArg Fin.val hzx)
  · exfalso
    have hsub := length_le_of_nodup_subset [x, z'] N'
      (List.nodup_cons.mpr ⟨fun h => by rw [List.mem_singleton] at h; exact hzx h.symm,
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
      (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> assumption)
    simp only [List.length_cons, List.length_nil] at hsub
    omega

theorem contractLast_lift {m n : Nat} (G : SimpleGraph (m + 2))
    (hadj : G.adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ = true)
    (hdeg1 : G.deg ⟨m, by omega⟩ = 2) (hdeg2 : G.deg ⟨m + 1, by omega⟩ = 2)
    (hmn : m + 2 ≤ n) (R : SimpleGraph (2 * n - 1)) (htf : R.IsTriangleFree)
    (hdegR : ∀ y : Fin (2 * n - 1), R.deg y ≤ n - 2)
    (hemb : (contractLast G).EmbedsInCompl R) :
    G.EmbedsInCompl R := by
  let pm : Fin (m + 2) := ⟨m, by omega⟩
  let pl : Fin (m + 2) := ⟨m + 1, by omega⟩
  rcases other_nbr_of_deg_two G pm pl (by simp [pm]) (by simp [pl]) hadj hdeg1 with
    ⟨x₀, hx₀_adj, hx₀_uniq⟩
  rcases other_nbr_of_deg_two G pl pm (by simp [pl]) (by simp [pm]) (by rw [G.symm]; exact hadj) hdeg2 with
    ⟨y₀, hy₀_adj, hy₀_uniq⟩
  rcases hemb with ⟨φ, hφ_inj, hφ_maps⟩
  let c := φ ⟨m, Nat.lt_succ_self m⟩
  let a := φ ⟨x₀.val, by omega⟩
  let b := φ ⟨y₀.val, by omega⟩
  have hac : R.adj a c = false := by
    apply hφ_maps ⟨x₀.val, by omega⟩ ⟨m, Nat.lt_succ_self m⟩
    simp only [contractLast, x₀.isLt, ↓reduceDIte, Nat.lt_irrefl, Bool.or_eq_true]
    left; rw [G.symm]; exact hx₀_adj
  have hbc : R.adj b c = false := by
    apply hφ_maps ⟨y₀.val, by omega⟩ ⟨m, Nat.lt_succ_self m⟩
    simp only [contractLast, y₀.isLt, ↓reduceDIte, Nat.lt_irrefl, Bool.or_eq_true]
    right; rw [G.symm]; exact hy₀_adj
  let S := (List.finRange m).map (fun i => φ ⟨i.val, by omega⟩)
  have hc_not_S : c ∉ S := by
    intro hm
    rcases List.mem_map.mp hm with ⟨i, _, hi⟩
    have := hφ_inj hi
    have hval := congrArg Fin.val this
    have := i.isLt
    simp at hval
    omega
  let U_all := (List.finRange (2 * n - 1)).filter fun z => !(z ∈ S)
  let U := U_all.erase c
  have hU_nd : U.Nodup := ((List.nodup_finRange _).filter _).erase c
  have hS_len : S.length = m := by simp [S, List.length_finRange]
  have hUall_len : U_all.length + S.length ≥ 2 * n - 1 := by
    have hpart := filter_add_filter_not (List.finRange (2 * n - 1)) (fun z => decide (z ∈ S))
    have hle : ((List.finRange (2 * n - 1)).filter fun z => decide (z ∈ S)).length ≤ S.length := by
      have hnd : S.Nodup := by
        have : ∀ (K : List (Fin m)), K.Nodup → (K.map fun i => φ ⟨i.val, by omega⟩).Nodup := by
          intro K hK
          induction K with
          | nil => simp
          | cons d ds ih =>
            have hnd := List.nodup_cons.mp hK
            refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨e, he, hed⟩
            have heq := Fin.ext (by simpa using congrArg Fin.val (hφ_inj hed))
            exact hnd.1 (heq ▸ he)
        exact this _ (List.nodup_finRange m)
      exact length_le_of_nodup_subset _ _ ((List.nodup_finRange _).filter _)
        (fun z hz => by simp only [List.mem_filter, decide_eq_true_eq] at hz; exact hz.2)
    have hcongr : U_all.length = ((List.finRange (2 * n - 1)).filter fun z => !(decide (z ∈ S))).length :=
      filter_length_congr _ _ _ (fun z _ => by simp)
    rw [List.length_finRange] at hpart
    omega
  have hc_Uall : c ∈ U_all := List.mem_filter.mpr ⟨List.mem_finRange c, by simp [hc_not_S]⟩
  have hU_len : n ≤ U.length := by
    have := length_erase_of_mem hc_Uall
    dsimp only [U]
    omega
  have hU_prop : ∀ z ∈ U, z ∉ S ∧ z ≠ c := by
    intro z hz
    have hza := List.mem_of_mem_erase hz
    have hzc : z ≠ c := fun heq => notMem_erase_of_nodup ((List.nodup_finRange _).filter _) (heq ▸ hz)
    simp only [U_all, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hza
    exact ⟨hza.2, hzc⟩
  let S₁ := U.filter fun z => R.adj c z
  let S₂ := U.filter fun z => !(R.adj c z)
  have hex_pair : ∃ (z₁ z₂ : Fin (2 * n - 1)),
      z₁ ∉ S ∧ z₂ ∉ S ∧ z₁ ≠ z₂ ∧
      R.adj z₁ z₂ = false ∧ R.adj a z₁ = false ∧ R.adj b z₂ = false := by
    by_cases hB1 : ∃ z ∈ S₂, R.adj a z = false
    · rcases hB1 with ⟨z, hzS₂, haz⟩
      have hzU := (List.mem_filter.mp hzS₂).1
      have hzc := (List.mem_filter.mp hzS₂).2
      have hcz : R.adj c z = false := by cases hv : R.adj c z <;> simp_all
      refine ⟨z, c, (hU_prop z hzU).1, hc_not_S, (hU_prop z hzU).2, ?_, haz, hbc⟩
      rw [R.symm]; exact hcz
    · by_cases hB2 : ∃ z ∈ S₂, R.adj b z = false
      · rcases hB2 with ⟨z, hzS₂, hbz⟩
        have hzU := (List.mem_filter.mp hzS₂).1
        have hzc := (List.mem_filter.mp hzS₂).2
        have hcz : R.adj c z = false := by cases hv : R.adj c z <;> simp_all
        exact ⟨c, z, hc_not_S, (hU_prop z hzU).1, (hU_prop z hzU).2.symm, hcz, hac, hbz⟩
      · -- Case B3: every `z ∈ S₂` is adjacent to BOTH `a` and `b`
        have ha_S₂ : ∀ z ∈ S₂, R.adj a z = true := fun z hz => by
          by_cases had : R.adj a z = true
          · exact had
          · exfalso; exact hB1 ⟨z, hz, by cases hv : R.adj a z <;> simp_all⟩
        have hb_S₂ : ∀ z ∈ S₂, R.adj b z = true := fun z hz => by
          by_cases had : R.adj b z = true
          · exact had
          · exfalso; exact hB2 ⟨z, hz, by cases hv : R.adj b z <;> simp_all⟩
        let W₁ := S₁.filter fun z => !(R.adj a z)
        let W₂ := S₁.filter fun z => !(R.adj b z)
        have hS_split := filter_add_filter_not U (fun z => R.adj c z)
        have hW₁_len : 2 ≤ W₁.length := by
          -- Every `z ∈ U` with `R.adj a z = false` must be in `S₁`, hence in `W₁`
          have hsub : (U.filter fun z => !(R.adj a z)).length ≤ W₁.length := by
            apply length_le_of_nodup_subset _ _ (hU_nd.filter _)
            intro z hz
            simp only [List.mem_filter] at hz
            have hzS₁ : z ∈ S₁ := by
              refine List.mem_filter.mpr ⟨hz.1, ?_⟩
              by_cases hcz : R.adj c z = true
              · exact hcz
              · exfalso
                have hzS₂ : z ∈ S₂ := List.mem_filter.mpr ⟨hz.1, by cases hv : R.adj c z <;> simp_all⟩
                have := ha_S₂ z hzS₂
                rw [this] at hz; simp at hz
            exact List.mem_filter.mpr ⟨hzS₁, hz.2⟩
          have hU_part := filter_add_filter_not U (fun z => R.adj a z)
          have hbad : (U.filter fun z => R.adj a z).length ≤ R.deg a := by
            apply length_le_of_nodup_subset _ _ (hU_nd.filter _)
            intro z hz
            exact List.mem_filter.mpr ⟨List.mem_finRange z, (List.mem_filter.mp hz).2⟩
          have := hdegR a
          omega
        have hW₂_len : 2 ≤ W₂.length := by
          have hsub : (U.filter fun z => !(R.adj b z)).length ≤ W₂.length := by
            apply length_le_of_nodup_subset _ _ (hU_nd.filter _)
            intro z hz
            simp only [List.mem_filter] at hz
            have hzS₁ : z ∈ S₁ := by
              refine List.mem_filter.mpr ⟨hz.1, ?_⟩
              by_cases hcz : R.adj c z = true
              · exact hcz
              · exfalso
                have hzS₂ : z ∈ S₂ := List.mem_filter.mpr ⟨hz.1, by cases hv : R.adj c z <;> simp_all⟩
                have := hb_S₂ z hzS₂
                rw [this] at hz; simp at hz
            exact List.mem_filter.mpr ⟨hzS₁, hz.2⟩
          have hU_part := filter_add_filter_not U (fun z => R.adj b z)
          have hbad : (U.filter fun z => R.adj b z).length ≤ R.deg b := by
            apply length_le_of_nodup_subset _ _ (hU_nd.filter _)
            intro z hz
            exact List.mem_filter.mpr ⟨List.mem_finRange z, (List.mem_filter.mp hz).2⟩
          have := hdegR b
          omega
        have hW₁_ne : W₁ ≠ [] := by intro h; rw [h] at hW₁_len; simp at hW₁_len
        rcases List.exists_mem_of_ne_nil W₁ hW₁_ne with ⟨w₁, hw₁⟩
        let W₂' := W₂.erase w₁
        have hW₂'_pos : 1 ≤ W₂'.length := by
          by_cases hw₁2 : w₁ ∈ W₂
          · have := length_erase_of_mem hw₁2; dsimp only [W₂']; omega
          · have her : ∀ l : List (Fin (2 * n - 1)), w₁ ∉ l → l.erase w₁ = l := fun l hl => by
              induction l with
              | nil => rfl
              | cons q qs ih =>
                have hne : q ≠ w₁ := fun h => hl (h ▸ List.mem_cons_self)
                have hqs : w₁ ∉ qs := fun h => hl (List.mem_cons_of_mem _ h)
                simp [hne, ih hqs]
            dsimp only [W₂']; rw [her W₂ hw₁2]; omega
        have hW₂'_ne : W₂' ≠ [] := by intro h; rw [h] at hW₂'_pos; simp at hW₂'_pos
        rcases List.exists_mem_of_ne_nil W₂' hW₂'_ne with ⟨w₂, hw₂'⟩
        have hw₂ : w₂ ∈ W₂ := List.mem_of_mem_erase hw₂'
        have hne12 : w₁ ≠ w₂ := fun heq =>
          notMem_erase_of_nodup ((hU_nd.filter _).filter _) (heq ▸ hw₂')
        have hw₁_S₁ := (List.mem_filter.mp hw₁).1
        have hw₂_S₁ := (List.mem_filter.mp hw₂).1
        have hw₁_U := (List.mem_filter.mp hw₁_S₁).1
        have hw₂_U := (List.mem_filter.mp hw₂_S₁).1
        have hc1 : R.adj c w₁ = true := (List.mem_filter.mp hw₁_S₁).2
        have hc2 : R.adj c w₂ = true := (List.mem_filter.mp hw₂_S₁).2
        have h12 : R.adj w₁ w₂ = false := htf w₁ c w₂ (by rw [R.symm]; exact hc1) hc2
        have haw₁ : R.adj a w₁ = false := by
          have := (List.mem_filter.mp hw₁).2
          cases hv : R.adj a w₁ <;> simp_all
        have hbw₂ : R.adj b w₂ = false := by
          have := (List.mem_filter.mp hw₂).2
          cases hv : R.adj b w₂ <;> simp_all
        exact ⟨w₁, w₂, (hU_prop w₁ hw₁_U).1, (hU_prop w₂ hw₂_U).1, hne12, h12, haw₁, hbw₂⟩
  rcases hex_pair with ⟨z₁, z₂, hz₁S, hz₂S, hne12, hz12, haz₁, hbz₂⟩
  let ψ : Fin (m + 2) → Fin (2 * n - 1) := fun x =>
    if hx : x.val < m then φ ⟨x.val, by omega⟩ else if x.val = m then z₁ else z₂
  have hz₁_nφ : ∀ i : Fin m, φ ⟨i.val, by omega⟩ ≠ z₁ := fun i heq =>
    hz₁S (List.mem_map.mpr ⟨i, List.mem_finRange i, heq⟩)
  have hz₂_nφ : ∀ i : Fin m, φ ⟨i.val, by omega⟩ ≠ z₂ := fun i heq =>
    hz₂S (List.mem_map.mpr ⟨i, List.mem_finRange i, heq⟩)
  have hψ_lt : ∀ (x : Fin (m + 2)) (hx : x.val < m), ψ x = φ ⟨x.val, by omega⟩ := fun x hx => by
    simp [ψ, hx]
  have hψ_m : ∀ (x : Fin (m + 2)), x.val = m → ψ x = z₁ := fun x hx => by
    simp [ψ, hx]
  have hψ_l : ∀ (x : Fin (m + 2)), ¬(x.val < m) → x.val ≠ m → ψ x = z₂ := fun x h1 h2 => by
    simp [ψ, h1, h2]
  refine ⟨ψ, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · rw [hψ_lt u hu, hψ_lt v hv] at huv
      exact Fin.ext (by simpa using congrArg Fin.val (hφ_inj huv))
    · rw [hψ_lt u hu] at huv
      by_cases hvm : v.val = m
      · rw [hψ_m v hvm] at huv; exact absurd huv (hz₁_nφ ⟨u.val, hu⟩)
      · rw [hψ_l v hv hvm] at huv; exact absurd huv (hz₂_nφ ⟨u.val, hu⟩)
    · rw [hψ_lt v hv] at huv
      by_cases hum : u.val = m
      · rw [hψ_m u hum] at huv; exact absurd huv.symm (hz₁_nφ ⟨v.val, hv⟩)
      · rw [hψ_l u hu hum] at huv; exact absurd huv.symm (hz₂_nφ ⟨v.val, hv⟩)
    · have hu_lt := u.isLt; have hv_lt := v.isLt
      by_cases hum : u.val = m <;> by_cases hvm : v.val = m
      · exact Fin.ext (by omega)
      · rw [hψ_m u hum, hψ_l v hv hvm] at huv; exact absurd huv hne12
      · rw [hψ_l u hu hum, hψ_m v hvm] at huv; exact absurd huv.symm hne12
      · exact Fin.ext (by omega)
  · intro u v huv
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · rw [hψ_lt u hu, hψ_lt v hv]
      apply hφ_maps ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      simp only [contractLast, hu, hv, ↓reduceDIte]
      exact huv
    · rw [hψ_lt u hu]
      by_cases hvm : v.val = m
      · rw [hψ_m v hvm]
        have hvm' : v = pm := Fin.ext hvm
        have hum' : (⟨u.val, hu⟩ : Fin m) = x₀ :=
          hx₀_uniq ⟨u.val, hu⟩ (by rw [G.symm, ← hvm']; exact huv)
        have hux : φ ⟨u.val, by omega⟩ = a := by
          have : (⟨u.val, by omega⟩ : Fin (m + 1)) = ⟨x₀.val, by omega⟩ :=
            Fin.ext (by simpa using congrArg Fin.val hum')
          rw [this]
        rw [hux]
        exact haz₁
      · rw [hψ_l v hv hvm]
        have hv_lt := v.isLt
        have hvl : v = pl := Fin.ext (by simp [pl]; omega)
        have huy' : (⟨u.val, hu⟩ : Fin m) = y₀ :=
          hy₀_uniq ⟨u.val, hu⟩ (by rw [G.symm, ← hvl]; exact huv)
        have huy : φ ⟨u.val, by omega⟩ = b := by
          have : (⟨u.val, by omega⟩ : Fin (m + 1)) = ⟨y₀.val, by omega⟩ :=
            Fin.ext (by simpa using congrArg Fin.val huy')
          rw [this]
        rw [huy]
        exact hbz₂
    · rw [hψ_lt v hv, R.symm]
      by_cases hum : u.val = m
      · rw [hψ_m u hum]
        have hum' : u = pm := Fin.ext hum
        have hvm' : (⟨v.val, hv⟩ : Fin m) = x₀ := hx₀_uniq ⟨v.val, hv⟩ (by rw [← hum']; exact huv)
        have hvx : φ ⟨v.val, by omega⟩ = a := by
          have : (⟨v.val, by omega⟩ : Fin (m + 1)) = ⟨x₀.val, by omega⟩ :=
            Fin.ext (by simpa using congrArg Fin.val hvm')
          rw [this]
        rw [hvx]
        exact haz₁
      · rw [hψ_l u hu hum]
        have hu_lt := u.isLt
        have hul : u = pl := Fin.ext (by simp [pl]; omega)
        have hvy' : (⟨v.val, hv⟩ : Fin m) = y₀ := hy₀_uniq ⟨v.val, hv⟩ (by rw [← hul]; exact huv)
        have hvy : φ ⟨v.val, by omega⟩ = b := by
          have : (⟨v.val, by omega⟩ : Fin (m + 1)) = ⟨y₀.val, by omega⟩ :=
            Fin.ext (by simpa using congrArg Fin.val hvy')
          rw [this]
        rw [hvy]
        exact hbz₂
    · have hu_lt := u.isLt; have hv_lt := v.isLt
      by_cases hum : u.val = m <;> by_cases hvm : v.val = m
      · have : u = v := Fin.ext (by omega)
        subst this; rw [G.loopless] at huv; cases huv
      · rw [hψ_m u hum, hψ_l v hv hvm]; exact hz12
      · rw [hψ_l u hu hum, hψ_m v hvm]; rw [R.symm]; exact hz12
      · have : u = v := Fin.ext (by omega)
        subst this; rw [G.loopless] at huv; cases huv

/-- A graph `H : SimpleGraph ℓ` is a minimal core of excess `k` if `ℓ ≥ 2`, `δ(H) ≥ 2`,
    no two vertices of degree `2` are adjacent, and `H.edgeCount = ℓ + k` (`k ≥ 1`). -/
def SimpleGraph.IsMinCore {ℓ : Nat} (H : SimpleGraph ℓ) (k : Nat) : Prop :=
  2 ≤ ℓ ∧ 1 ≤ k ∧ H.edgeCount = ℓ + k ∧
  (∀ v : Fin ℓ, 2 ≤ H.deg v) ∧
  (∀ u v : Fin ℓ, H.adj u v = true → H.deg u = 2 → H.deg v = 2 → False)

theorem connected_deg_pos {m : Nat} (hm : 2 ≤ m) (G : SimpleGraph m) (hc : G.IsConnected)
    (v : Fin m) : 1 ≤ G.deg v := by
  have hex : ∃ u : Fin m, u ≠ v := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [hv] at this⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; exact hv this.symm⟩
  rcases hex with ⟨u, huv⟩
  have hr := hc.2 v u
  have hstep : ∀ w : Fin m, Reachable G v w → w ≠ v → 1 ≤ G.deg v := by
    intro w hvw
    induction hvw with
    | refl => intro h; exact False.elim (h rfl)
    | @step b c _ hbc ih =>
      intro hcv
      by_cases hbv : b = v
      · subst hbv
        have hlen : 1 ≤ ((List.finRange m).filter fun x => G.adj b x).length := by
          have hm : c ∈ (List.finRange m).filter fun x => G.adj b x :=
            List.mem_filter.mpr ⟨List.mem_finRange c, hbc⟩
          exact List.length_pos_of_mem hm
        exact hlen
      · exact ih hbv
  exact hstep u hr huv

theorem edgeCount_gt_of_core_deg {m : Nat} (hm : 2 ≤ m) (G : SimpleGraph m)
    (hmin : ∀ v : Fin m, 2 ≤ G.deg v)
    (hnoadj2 : ∀ u v : Fin m, G.adj u v = true → G.deg u = 2 → G.deg v = 2 → False) :
    m + 1 ≤ G.edgeCount := by
  apply Classical.byContradiction
  intro hno
  have hle : G.edgeCount ≤ m := by omega
  have hsum : ((List.finRange m).map G.deg).sum ≤ 2 * m := by
    rw [← two_mul_edgeCount_eq_sum_deg]; omega
  have hall2 : ∀ v : Fin m, G.deg v = 2 := by
    intro v
    apply Classical.byContradiction
    intro hne
    have hgt : 3 ≤ G.deg v := by have := hmin v; omega
    have h1 : (List.finRange m).length * 2 < ((List.finRange m).map G.deg).sum := by
      have hge : ((List.finRange m).map G.deg).sum ≥
          ((List.finRange m).map fun _ => 2).sum + 1 := by
        have hv_mem : v ∈ List.finRange m := List.mem_finRange v
        have hsum_er : ((List.finRange m).map G.deg).sum =
            G.deg v + (((List.finRange m).erase v).map G.deg).sum := by
          clear hsum hle hno
          have h1 : ∀ (L : List (Fin m)), L.Nodup → v ∈ L →
              (L.map G.deg).sum = G.deg v + ((L.erase v).map G.deg).sum := by
            intro L hL hvL
            induction L with
            | nil => cases hvL
            | cons z zs ih =>
              simp only [List.erase_cons]
              split
              · next hz => simp only [beq_iff_eq] at hz; subst hz; simp [List.map_cons, List.sum_cons]
              · next hz =>
                simp only [beq_iff_eq] at hz
                have hvzs : v ∈ zs := by
                  rcases List.mem_cons.mp hvL with rfl | hmem; exact absurd rfl hz; exact hmem
                simp only [List.map_cons, List.sum_cons, ih (List.nodup_cons.mp hL).2 hvzs]; omega
          exact h1 _ (List.nodup_finRange m) hv_mem
        have hge_er : ((List.finRange m).erase v).length * 2 ≤
            (((List.finRange m).erase v).map G.deg).sum :=
          const_le_sum_map _ G.deg 2 (fun x _ => hmin x)
        have hlen_er := length_erase_of_mem hv_mem
        rw [List.length_finRange] at hlen_er
        rw [sum_map_const, List.length_finRange]
        omega
      rw [sum_map_const] at hge
      omega
    rw [List.length_finRange] at h1
    omega
  have hdeg0 : G.deg ⟨0, by omega⟩ = 2 := hall2 ⟨0, by omega⟩
  let N0 := (List.finRange m).filter fun x => G.adj ⟨0, by omega⟩ x
  have hN0_ne : N0 ≠ [] := by intro h; have : N0.length = 2 := hdeg0; rw [h] at this; simp at this
  rcases List.exists_mem_of_ne_nil N0 hN0_ne with ⟨u, hu⟩
  have hadj0u : G.adj ⟨0, by omega⟩ u = true := (List.mem_filter.mp hu).2
  exact hnoadj2 ⟨0, by omega⟩ u hadj0u (hall2 _) (hall2 _)

theorem reduce_to_core {n k : Nat} (hn : 1 ≤ n)
    (R : SimpleGraph (2 * n - 1)) (htf : R.IsTriangleFree)
    (hdegR : ∀ y : Fin (2 * n - 1), R.deg y ≤ n - 2)
    (hcore : ∀ {ℓ k' : Nat} (H : SimpleGraph ℓ), H.IsMinCore k' → k' ≤ k → H.EmbedsInCompl R) :
    ∀ (m : Nat), 1 ≤ m → m ≤ n →
      ∀ (G : SimpleGraph m), G.IsConnected → G.edgeCount ≤ m + k → G.EmbedsInCompl R := by
  suffices hbound : ∀ (N m : Nat), m ≤ N → 1 ≤ m → m ≤ n →
      ∀ (G : SimpleGraph m), G.IsConnected → G.edgeCount ≤ m + k → G.EmbedsInCompl R by
    intro m hm1 hmn G hGc hGe
    exact hbound m m (Nat.le_refl m) hm1 hmn G hGc hGe
  intro N
  induction N with
  | zero =>
    intro m hmN hm1
    omega
  | succ N ih =>
    intro m hmN hm1 hmn G hGc hGe
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have hp_pos : 0 < 2 * n - 1 := by omega
        refine ⟨fun _ => ⟨0, hp_pos⟩, ?_, ?_⟩
        · intro a b _; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
        · intro a b hab
          have : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
          subst this; rw [G.loopless] at hab; cases hab
      | succ m'' =>
        have hm2 : 2 ≤ m'' + 2 := by omega
        by_cases hleaf : ∃ v : Fin (m'' + 2), G.deg v = 1
        · rcases hleaf with ⟨v, hv⟩
          let last : Fin (m'' + 2) := ⟨m'' + 1, Nat.lt_succ_self (m'' + 1)⟩
          let Gs := G.swapGraph v last
          have hGs_deg : Gs.deg last = 1 := by
            rw [G.swapGraph_deg v last last]
            have hswap : swapFin v last last = v := by
              dsimp [swapFin]
              by_cases hlv : last = v
              · simp [hlv]
              · simp [hlv]
            rw [hswap]; exact hv
          have hGs_conn : Gs.IsConnected := G.swapGraph_connected v last hGc
          have hGs_e : Gs.edgeCount = G.edgeCount := G.swapGraph_edgeCount v last
          let Gd := delLast Gs
          have hGd_conn : Gd.IsConnected := delLast_connected Gs (by omega) hGs_conn hGs_deg
          have hGd_e : Gd.edgeCount + 1 = Gs.edgeCount := delLast_edgeCount Gs hGs_deg
          have hGd_emb : Gd.EmbedsInCompl R :=
            ih (m'' + 1) (by omega) (by omega) (by omega) Gd hGd_conn (by omega)
          exact G.swapGraph_embeds R v last (delLast_lift Gs hGs_deg hmn R hdegR hGd_emb)
        · have hmin2 : ∀ v : Fin (m'' + 2), 2 ≤ G.deg v := by
            intro v
            have h1 := connected_deg_pos hm2 G hGc v
            have hne : G.deg v ≠ 1 := fun heq => hleaf ⟨v, heq⟩
            omega
          by_cases hadj2 : ∃ u₁ u₂ : Fin (m'' + 2),
              G.adj u₁ u₂ = true ∧ G.deg u₁ = 2 ∧ G.deg u₂ = 2
          · rcases hadj2 with ⟨u₁, u₂, hadj12, hdu1, hdu2⟩
            have hne12 : u₁ ≠ u₂ := fun heq => by subst heq; rw [G.loopless] at hadj12; cases hadj12
            let pm : Fin (m'' + 2) := ⟨m'', by omega⟩
            let pl : Fin (m'' + 2) := ⟨m'' + 1, by omega⟩
            have hpml_ne : pm ≠ pl := fun h => by
              have := congrArg Fin.val h; simp [pm, pl] at this
            let G₁ := G.swapGraph u₁ pm
            let u₂' := swapFin u₁ pm u₂
            have hu₂'_ne_pm : u₂' ≠ pm := fun heq => by
              have h2 := congrArg (swapFin u₁ pm) heq
              rw [swapFin_invol] at h2
              have hpm : swapFin u₁ pm pm = u₁ := by
                dsimp [swapFin]
                by_cases h : pm = u₁ <;> simp [h]
              exact hne12 (h2.trans hpm).symm
            let G₂ := G₁.swapGraph u₂' pl
            have hswap_pm : swapFin u₂' pl pm = pm := by
              dsimp [swapFin]
              simp [hu₂'_ne_pm.symm, hpml_ne]
            have hG₂_adj : G₂.adj pm pl = true := by
              change G₁.adj (swapFin u₂' pl pm) (swapFin u₂' pl pl) = true
              rw [hswap_pm]
              have hspl : swapFin u₂' pl pl = u₂' := by
                dsimp [swapFin]; by_cases h : pl = u₂' <;> simp [h]
              rw [hspl]
              change G.adj (swapFin u₁ pm pm) (swapFin u₁ pm u₂') = true
              have hspm : swapFin u₁ pm pm = u₁ := by
                dsimp [swapFin]; by_cases h : pm = u₁ <;> simp [h]
              rw [hspm]
              dsimp only [u₂']; rw [swapFin_invol]
              exact hadj12
            have hG₂_deg1 : G₂.deg pm = 2 := by
              rw [G₁.swapGraph_deg, hswap_pm, G.swapGraph_deg]
              have hspm : swapFin u₁ pm pm = u₁ := by
                dsimp [swapFin]; by_cases h : pm = u₁ <;> simp [h]
              rw [hspm]; exact hdu1
            have hG₂_deg2 : G₂.deg pl = 2 := by
              rw [G₁.swapGraph_deg]
              have hspl : swapFin u₂' pl pl = u₂' := by
                dsimp [swapFin]; by_cases h : pl = u₂' <;> simp [h]
              rw [hspl, G.swapGraph_deg]
              dsimp only [u₂']; rw [swapFin_invol]
              exact hdu2
            have hG₂_conn : G₂.IsConnected :=
              SimpleGraph.swapGraph_connected G₁ u₂' pl (G.swapGraph_connected u₁ pm hGc)
            have hG₂_e : G₂.edgeCount = G.edgeCount :=
              (G₁.swapGraph_edgeCount u₂' pl).trans (G.swapGraph_edgeCount u₁ pm)
            let Gc := contractLast G₂
            have hGc_conn : Gc.IsConnected := contractLast_connected G₂ hG₂_conn
            have hGc_e : Gc.edgeCount + 1 ≤ G₂.edgeCount := contractLast_edgeCount G₂ hG₂_adj
            have hGc_emb : Gc.EmbedsInCompl R :=
              ih (m'' + 1) (by omega) (by omega) (by omega) Gc hGc_conn (by omega)
            exact G.swapGraph_embeds R u₁ pm
              (G₁.swapGraph_embeds R u₂' pl
                (contractLast_lift G₂ hG₂_adj hG₂_deg1 hG₂_deg2 hmn R htf hdegR hGc_emb))
          · have hnoadj2 : ∀ u v : Fin (m'' + 2),
                G.adj u v = true → G.deg u = 2 → G.deg v = 2 → False := fun u v hadj hu hv =>
              hadj2 ⟨u, v, hadj, hu, hv⟩
            have hge : m'' + 2 + 1 ≤ G.edgeCount :=
              edgeCount_gt_of_core_deg hm2 G hmin2 hnoadj2
            let k' := G.edgeCount - (m'' + 2)
            have hmc : G.IsMinCore k' :=
              ⟨hm2, by omega, by omega, hmin2, hnoadj2⟩
            exact hcore G hmc (by omega)

/-! ## Section 5: Reflected Pure-`Nat` Polynomial Certificates (`FastPoly`) and `11k ≤ p` Bounds -/

private def lAdd {α : Type} (add : α → α → α) : List α → List α → List α
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => add a b :: lAdd add as bs

private def lScale {α : Type} (mul : α → α → α) (a : α) : List α → List α
  | [] => []
  | b :: bs => mul a b :: lScale mul a bs

private def lMul {α : Type} (zero : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: as, bs => lAdd add (lScale mul a bs) (zero :: lMul zero add mul as bs)

private def lLe {α : Type} (zero : α) (le : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | a :: as, [] => le a zero && lLe zero le as []
  | a :: as, b :: bs => le a b && lLe zero le as bs

private def lLt {α : Type} (zero : α) (le lt : α → α → Bool) : List α → List α → Bool
  | [], [] => false
  | [], b :: _ => lt zero b
  | _ :: _, [] => false
  | a :: as, b :: bs => lt a b && lLe zero le as bs

private def lEval {α : Type} (ev : α → Nat) (x : Nat) : List α → Nat
  | [] => 0
  | a :: as => ev a + x * lEval ev x as

private theorem lEval_lAdd {α : Type} (ev : α → Nat) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (x : Nat) :
    ∀ p q : List α, lEval ev x (lAdd add p q) = lEval ev x p + lEval ev x q
  | [], _ => by simp [lAdd, lEval]
  | _ :: _, [] => by simp [lAdd, lEval]
  | a :: as, b :: bs => by
    simp only [lAdd, lEval]
    rw [hadd a b, lEval_lAdd ev add hadd x as bs, Nat.mul_add]
    omega

private theorem lEval_lScale {α : Type} (ev : α → Nat) (mul : α → α → α)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : Nat) (a : α) :
    ∀ bs : List α, lEval ev x (lScale mul a bs) = ev a * lEval ev x bs
  | [] => by simp [lScale, lEval]
  | b :: bs => by
    simp only [lScale, lEval]
    rw [hmul a b, lEval_lScale ev mul hmul x a bs, Nat.mul_add]
    have h1 : x * (ev a * lEval ev x bs) = ev a * (x * lEval ev x bs) := by rw [Nat.mul_left_comm]
    omega

private theorem lEval_lMul {α : Type} (ev : α → Nat) (zero : α) (add mul : α → α → α)
    (hz : ev zero = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : Nat) :
    ∀ p q : List α, lEval ev x (lMul zero add mul p q) = lEval ev x p * lEval ev x q
  | [], _ => by simp [lMul, lEval]
  | a :: as, bs => by
    simp only [lMul]
    rw [lEval_lAdd ev add hadd x, lEval_lScale ev mul hmul x]
    simp only [lEval, hz, Nat.zero_add]
    rw [lEval_lMul ev zero add mul hz hadd hmul x as bs, Nat.add_mul, Nat.mul_assoc]

private theorem lLe_sound {α : Type} (ev : α → Nat) (zero : α) (le : α → α → Bool)
    (hz : ev zero = 0) (hle : ∀ a b, le a b = true → ev a ≤ ev b) (x : Nat) :
    ∀ p q : List α, lLe zero le p q = true → lEval ev x p ≤ lEval ev x q
  | [], _, _ => by simp [lEval]
  | a :: as, [], h => by
    simp only [lLe, Bool.and_eq_true] at h
    have h1 := hle a zero h.1
    have h2 := lLe_sound ev zero le hz hle x as [] h.2
    rw [hz] at h1
    simp only [lEval] at h2 ⊢
    have h3 : lEval ev x as = 0 := Nat.le_zero.mp h2
    rw [h3, Nat.mul_zero]
    omega
  | a :: as, b :: bs, h => by
    simp only [lLe, Bool.and_eq_true] at h
    have h1 := hle a b h.1
    have h2 := lLe_sound ev zero le hz hle x as bs h.2
    simp only [lEval]
    have h3 : x * lEval ev x as ≤ x * lEval ev x bs := Nat.mul_le_mul_left x h2
    omega

private theorem lLt_sound {α : Type} (ev : α → Nat) (zero : α) (le lt : α → α → Bool)
    (hz : ev zero = 0) (hle : ∀ a b, le a b = true → ev a ≤ ev b)
    (hlt : ∀ a b, lt a b = true → ev a < ev b) (x : Nat) :
    ∀ p q : List α, lLt zero le lt p q = true → lEval ev x p < lEval ev x q
  | [], [], h => by simp [lLt] at h
  | [], b :: bs, h => by
    simp only [lLt] at h
    have h1 := hlt zero b h
    rw [hz] at h1
    simp only [lEval]
    omega
  | _ :: _, [], h => by simp [lLt] at h
  | a :: as, b :: bs, h => by
    simp only [lLt, Bool.and_eq_true] at h
    have h1 := hlt a b h.1
    have h2 := lLe_sound ev zero le hz hle x as bs h.2
    simp only [lEval]
    have h3 : x * lEval ev x as ≤ x * lEval ev x bs := Nat.mul_le_mul_left x h2
    omega

private abbrev P0 := Nat
private abbrev P1 := List P0
private abbrev P2 := List P1
private abbrev P3 := List P2
private abbrev P4 := List P3
private abbrev P5 := List P4

private def le0 := Nat.ble
private def lt0 (a b : Nat) := Nat.ble (a + 1) b

private def z1 : P1 := []
private def add1 := lAdd Nat.add
private def mul1 := lMul 0 Nat.add Nat.mul
private def le1 := lLe 0 le0
private def lt1 := lLt 0 le0 lt0
private def ev1 (x0 : Nat) := lEval id x0

private def z2 : P2 := []
private def add2 := lAdd add1
private def mul2 := lMul z1 add1 mul1
private def le2 := lLe z1 le1
private def lt2 := lLt z1 le1 lt1
private def ev2 (x0 x1 : Nat) := lEval (ev1 x0) x1

private def z3 : P3 := []
private def add3 := lAdd add2
private def mul3 := lMul z2 add2 mul2
private def le3 := lLe z2 le2
private def lt3 := lLt z2 le2 lt2
private def ev3 (x0 x1 x2 : Nat) := lEval (ev2 x0 x1) x2

private def z4 : P4 := []
private def add4 := lAdd add3
private def mul4 := lMul z3 add3 mul3
private def le4 := lLe z3 le3
private def lt4 := lLt z3 le3 lt3
private def ev4 (x0 x1 x2 x3 : Nat) := lEval (ev3 x0 x1 x2) x3

private def add5 := lAdd add4
private def mul5 := lMul z4 add4 mul4
private def le5 := lLe z4 le4
private def lt5 := lLt z4 le4 lt4
private def ev5 (x0 x1 x2 x3 x4 : Nat) := lEval (ev4 x0 x1 x2 x3) x4

private theorem ev1_add (x0 : Nat) (a b : P1) : ev1 x0 (add1 a b) = ev1 x0 a + ev1 x0 b :=
  lEval_lAdd id Nat.add (fun _ _ => rfl) x0 a b
private theorem ev1_mul (x0 : Nat) (a b : P1) : ev1 x0 (mul1 a b) = ev1 x0 a * ev1 x0 b :=
  lEval_lMul id 0 Nat.add Nat.mul rfl (fun _ _ => rfl) (fun _ _ => rfl) x0 a b
private theorem le1_ok (x0 : Nat) (a b : P1) : le1 a b = true → ev1 x0 a ≤ ev1 x0 b :=
  lLe_sound id 0 le0 rfl (fun _ _ h => Nat.ble_eq.mp h) x0 a b
private theorem lt1_ok (x0 : Nat) (a b : P1) : lt1 a b = true → ev1 x0 a < ev1 x0 b :=
  lLt_sound id 0 le0 lt0 rfl (fun _ _ h => Nat.ble_eq.mp h) (fun _ _ h => Nat.ble_eq.mp h) x0 a b

private theorem ev2_add (x0 x1 : Nat) (a b : P2) : ev2 x0 x1 (add2 a b) = ev2 x0 x1 a + ev2 x0 x1 b :=
  lEval_lAdd (ev1 x0) add1 (ev1_add x0) x1 a b
private theorem ev2_mul (x0 x1 : Nat) (a b : P2) : ev2 x0 x1 (mul2 a b) = ev2 x0 x1 a * ev2 x0 x1 b :=
  lEval_lMul (ev1 x0) z1 add1 mul1 rfl (ev1_add x0) (ev1_mul x0) x1 a b
private theorem le2_ok (x0 x1 : Nat) (a b : P2) : le2 a b = true → ev2 x0 x1 a ≤ ev2 x0 x1 b :=
  lLe_sound (ev1 x0) z1 le1 rfl (le1_ok x0) x1 a b
private theorem lt2_ok (x0 x1 : Nat) (a b : P2) : lt2 a b = true → ev2 x0 x1 a < ev2 x0 x1 b :=
  lLt_sound (ev1 x0) z1 le1 lt1 rfl (le1_ok x0) (lt1_ok x0) x1 a b

private theorem ev3_add (x0 x1 x2 : Nat) (a b : P3) : ev3 x0 x1 x2 (add3 a b) = ev3 x0 x1 x2 a + ev3 x0 x1 x2 b :=
  lEval_lAdd (ev2 x0 x1) add2 (ev2_add x0 x1) x2 a b
private theorem ev3_mul (x0 x1 x2 : Nat) (a b : P3) : ev3 x0 x1 x2 (mul3 a b) = ev3 x0 x1 x2 a * ev3 x0 x1 x2 b :=
  lEval_lMul (ev2 x0 x1) z2 add2 mul2 rfl (ev2_add x0 x1) (ev2_mul x0 x1) x2 a b
private theorem le3_ok (x0 x1 x2 : Nat) (a b : P3) : le3 a b = true → ev3 x0 x1 x2 a ≤ ev3 x0 x1 x2 b :=
  lLe_sound (ev2 x0 x1) z2 le2 rfl (le2_ok x0 x1) x2 a b
private theorem lt3_ok (x0 x1 x2 : Nat) (a b : P3) : lt3 a b = true → ev3 x0 x1 x2 a < ev3 x0 x1 x2 b :=
  lLt_sound (ev2 x0 x1) z2 le2 lt2 rfl (le2_ok x0 x1) (lt2_ok x0 x1) x2 a b

private theorem ev4_add (x0 x1 x2 x3 : Nat) (a b : P4) : ev4 x0 x1 x2 x3 (add4 a b) = ev4 x0 x1 x2 x3 a + ev4 x0 x1 x2 x3 b :=
  lEval_lAdd (ev3 x0 x1 x2) add3 (ev3_add x0 x1 x2) x3 a b
private theorem ev4_mul (x0 x1 x2 x3 : Nat) (a b : P4) : ev4 x0 x1 x2 x3 (mul4 a b) = ev4 x0 x1 x2 x3 a * ev4 x0 x1 x2 x3 b :=
  lEval_lMul (ev3 x0 x1 x2) z3 add3 mul3 rfl (ev3_add x0 x1 x2) (ev3_mul x0 x1 x2) x3 a b
private theorem le4_ok (x0 x1 x2 x3 : Nat) (a b : P4) : le4 a b = true → ev4 x0 x1 x2 x3 a ≤ ev4 x0 x1 x2 x3 b :=
  lLe_sound (ev3 x0 x1 x2) z3 le3 rfl (le3_ok x0 x1 x2) x3 a b
private theorem lt4_ok (x0 x1 x2 x3 : Nat) (a b : P4) : lt4 a b = true → ev4 x0 x1 x2 x3 a < ev4 x0 x1 x2 x3 b :=
  lLt_sound (ev3 x0 x1 x2) z3 le3 lt3 rfl (le3_ok x0 x1 x2) (lt3_ok x0 x1 x2) x3 a b

private theorem ev5_add (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    ev5 x0 x1 x2 x3 x4 (add5 a b) = ev5 x0 x1 x2 x3 x4 a + ev5 x0 x1 x2 x3 x4 b :=
  lEval_lAdd (ev4 x0 x1 x2 x3) add4 (ev4_add x0 x1 x2 x3) x4 a b
private theorem ev5_mul (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    ev5 x0 x1 x2 x3 x4 (mul5 a b) = ev5 x0 x1 x2 x3 x4 a * ev5 x0 x1 x2 x3 x4 b :=
  lEval_lMul (ev4 x0 x1 x2 x3) z4 add4 mul4 rfl (ev4_add x0 x1 x2 x3) (ev4_mul x0 x1 x2 x3) x4 a b
private theorem le5_sound (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    le5 a b = true → ev5 x0 x1 x2 x3 x4 a ≤ ev5 x0 x1 x2 x3 x4 b :=
  lLe_sound (ev4 x0 x1 x2 x3) z4 le4 rfl (le4_ok x0 x1 x2 x3) x4 a b
private theorem lt5_sound (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    lt5 a b = true → ev5 x0 x1 x2 x3 x4 a < ev5 x0 x1 x2 x3 x4 b :=
  lLt_sound (ev4 x0 x1 x2 x3) z4 le4 lt4 rfl (le4_ok x0 x1 x2 x3) (lt4_ok x0 x1 x2 x3) x4 a b

private def c5 (n : Nat) : P5 := [[[[[n]]]]]
private def v0 : P5 := [[[[[0, 1]]]]]
private def v1 : P5 := [[[[[], [1]]]]]
private def v2 : P5 := [[[[], [[1]]]]]
private def v3 : P5 := [[[], [[[1]]]]]
private def v4 : P5 := [[], [[[[1]]]]]
private def sc5 (c : Nat) (p : P5) : P5 := mul5 (c5 c) p
private def lin5 (a0 a1 a2 a3 a4 k : Nat) : P5 :=
  add5 (sc5 a0 v0) (add5 (sc5 a1 v1) (add5 (sc5 a2 v2) (add5 (sc5 a3 v3) (add5 (sc5 a4 v4) (c5 k)))))

private theorem ev5_c5 (x0 x1 x2 x3 x4 n : Nat) : ev5 x0 x1 x2 x3 x4 (c5 n) = n := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, c5]
private theorem ev5_v0 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v0 = x0 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v0]
private theorem ev5_v1 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v1 = x1 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v1]
private theorem ev5_v2 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v2 = x2 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v2]
private theorem ev5_v3 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v3 = x3 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v3]
private theorem ev5_v4 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v4 = x4 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v4]
private theorem ev5_sc5 (x0 x1 x2 x3 x4 c : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (sc5 c p) = c * ev5 x0 x1 x2 x3 x4 p := by
  simp [sc5, ev5_mul, ev5_c5]
private theorem ev5_lin5 (x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 k : Nat) :
    ev5 x0 x1 x2 x3 x4 (lin5 a0 a1 a2 a3 a4 k) =
    a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 + k := by
  simp only [lin5, ev5_add, ev5_sc5, ev5_v0, ev5_v1, ev5_v2, ev5_v3, ev5_v4, ev5_c5]
  omega

private def pA_t4 : P5 := lin5 4 6 8 6 2 12
private def pA_tm1_4 : P5 := lin5 4 6 8 6 2 8
private def pA_s4 : P5 := lin5 6 9 14 5 3 18
private def pA_M4 : P5 := lin5 6 11 22 11 5 22
private def pA_Mt4 : P5 := lin5 2 5 14 5 3 10
private def pA_w4 : P5 := lin5 16 22 44 22 10 44
private def pA_dm4 : P5 := lin5 10 11 22 11 5 22
private def pA_rm1_4 : P5 := lin5 4 4 0 0 0 4
private def pA_U4 : P5 := lin5 0 4 0 0 0 4
private def pA_a0 : P5 := lin5 0 1 0 0 0 1
private def pA_beta4 : P5 := mul5 v0 (add5 (add5 pA_Mt4 (sc5 4 v0)) (c5 4))

private theorem ev5_pA_t4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_t4 = 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12 := by simp [pA_t4, ev5_lin5]
private theorem ev5_pA_tm1_4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_tm1_4 = 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 8 := by simp [pA_tm1_4, ev5_lin5]
private theorem ev5_pA_s4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_s4 = 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18 := by simp [pA_s4, ev5_lin5]
private theorem ev5_pA_M4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_M4 = 6 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22 := by simp [pA_M4, ev5_lin5]
private theorem ev5_pA_Mt4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_Mt4 = 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10 := by simp [pA_Mt4, ev5_lin5]
private theorem ev5_pA_w4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_w4 = 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44 := by simp [pA_w4, ev5_lin5]
private theorem ev5_pA_dm4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_dm4 = 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22 := by simp [pA_dm4, ev5_lin5]
private theorem ev5_pA_rm1_4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_rm1_4 = 4 * d0 + 4 * v1 + 0 * dt + 0 * e3 + 0 * zp + 4 := by simp [pA_rm1_4, ev5_lin5]
private theorem ev5_pA_U4 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_U4 = 4 * v1 + 4 := by simp [pA_U4, ev5_lin5]
private theorem ev5_pA_a0 (d0 v1 dt e3 zp : Nat) : ev5 d0 v1 dt e3 zp pA_a0 = v1 + 1 := by simp [pA_a0, ev5_lin5]
private theorem ev5_pA_beta4 (d0 v1 dt e3 zp : Nat) :
    ev5 d0 v1 dt e3 zp pA_beta4 = d0 * ((2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10) + 4 * d0 + 4) := by
  simp [pA_beta4, pA_Mt4, ev5_mul, ev5_add, ev5_sc5, ev5_v0, ev5_c5, ev5_lin5]

private def pB_t4 : P5 := lin5 6 2 8 6 2 14
private def pB_tm1_4 : P5 := lin5 6 2 8 6 2 10
private def pB_s4 : P5 := lin5 9 3 14 5 3 21
private def pB_M4 : P5 := lin5 11 5 22 11 5 27
private def pB_Mt4 : P5 := lin5 5 3 14 5 3 13
private def pB_w4 : P5 := lin5 22 6 44 22 10 50
private def pB_dm4 : P5 := lin5 11 1 22 11 5 23
private def pB_rm1_4 : P5 := lin5 4 0 0 0 0 4
private def pB_U4 : P5 := lin5 4 4 0 0 0 8
private def pB_a0 : P5 := lin5 1 0 0 0 0 1

private theorem ev5_pB_t4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_t4 = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14 := by simp [pB_t4, ev5_lin5]
private theorem ev5_pB_tm1_4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_tm1_4 = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 10 := by simp [pB_tm1_4, ev5_lin5]
private theorem ev5_pB_s4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_s4 = 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21 := by simp [pB_s4, ev5_lin5]
private theorem ev5_pB_M4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_M4 = 11 * r1 + 5 * u + 22 * dt + 11 * e3 + 5 * zp + 27 := by simp [pB_M4, ev5_lin5]
private theorem ev5_pB_Mt4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_Mt4 = 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13 := by simp [pB_Mt4, ev5_lin5]
private theorem ev5_pB_w4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_w4 = 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50 := by simp [pB_w4, ev5_lin5]
private theorem ev5_pB_dm4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_dm4 = 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23 := by simp [pB_dm4, ev5_lin5]
private theorem ev5_pB_rm1_4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_rm1_4 = 4 * r1 + 4 := by simp [pB_rm1_4, ev5_lin5]
private theorem ev5_pB_U4 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_U4 = 4 * r1 + 4 * u + 8 := by simp [pB_U4, ev5_lin5]
private theorem ev5_pB_a0 (r1 u dt e3 zp : Nat) : ev5 r1 u dt e3 zp pB_a0 = r1 + 1 := by simp [pB_a0, ev5_lin5]

private def pA0_Mt4 : P5 := lin5 0 0 14 5 3 5
private def pA0_w4 : P5 := lin5 0 0 44 22 10 22
private def pA0_dm4 : P5 := lin5 0 0 22 11 5 11
private def pB0_Mt4 : P5 := lin5 0 3 14 5 3 8
private def pB0_w4 : P5 := lin5 0 6 44 22 10 28
private def pB0_dm4 : P5 := lin5 0 1 22 11 5 12

private theorem polyA_r1 (d0 v1 dt e3 zp : Nat) :
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    4 * w4 < (Mt4 + 8) * dm4 := by
  have h := lt5_sound d0 v1 dt e3 zp (sc5 4 pA_w4) (mul5 (add5 pA_Mt4 (c5 8)) pA_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_c5, ev5_pA_Mt4, ev5_pA_w4, ev5_pA_dm4] at h
  exact h

private theorem polyA_jdm_gt_w (d0 v1 dt e3 zp : Nat) :
    let t4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    4 * s4 * w4 < t4 * (Mt4 + 8) * dm4 := by
  have h := lt5_sound d0 v1 dt e3 zp (mul5 (sc5 4 pA_s4) pA_w4)
    (mul5 (mul5 pA_t4 (add5 pA_Mt4 (c5 8))) pA_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_c5, ev5_pA_t4, ev5_pA_s4, ev5_pA_Mt4, ev5_pA_w4, ev5_pA_dm4] at h
  exact h

private theorem polyA_B1_t (d0 v1 dt e3 zp : Nat) :
    let t4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12
    let tm1_4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 8
    let rm1_4 := 4 * d0 + 4 * v1 + 4
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    w4 * tm1_4 * rm1_4 + 4 * dm4 * w4 < t4 * dm4 * dm4 := by
  have h := lt5_sound d0 v1 dt e3 zp
    (add5 (mul5 (mul5 pA_w4 pA_tm1_4) pA_rm1_4) (mul5 (sc5 4 pA_dm4) pA_w4))
    (mul5 (mul5 pA_t4 pA_dm4) pA_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_pA_t4, ev5_pA_tm1_4, ev5_pA_rm1_4, ev5_pA_w4, ev5_pA_dm4] at h
  simpa using h

private def lhs_B1jA : P5 :=
  add5 (mul5 (sc5 4 pA_w4) (mul5 pA_t4 (add5 pA_Mt4 (c5 8)))) (mul5 (mul5 (sc5 4 pA_s4) pA_dm4) pA_w4)
private def rhs_B1jA : P5 :=
  add5 (mul5 (mul5 (mul5 pA_t4 (add5 pA_Mt4 (c5 8))) pA_dm4) pA_dm4) (mul5 (sc5 16 pA_w4) pA_s4)
private theorem chk_B1jA : lt5 lhs_B1jA rhs_B1jA = true := rfl

private theorem polyA_B1_jmin (d0 v1 dt e3 zp : Nat) :
    let t4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    4 * w4 * (t4 * (Mt4 + 8)) + 4 * s4 * dm4 * w4 <
      t4 * (Mt4 + 8) * dm4 * dm4 + 16 * w4 * s4 := by
  have h := lt5_sound d0 v1 dt e3 zp lhs_B1jA rhs_B1jA chk_B1jA
  simp only [lhs_B1jA, rhs_B1jA, ev5_add, ev5_mul, ev5_sc5, ev5_c5,
    ev5_pA_t4, ev5_pA_s4, ev5_pA_Mt4, ev5_pA_w4, ev5_pA_dm4] at h
  exact h

private theorem polyA_Amp_j_asym (d0 v1 dt e3 zp : Nat) :
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    36 * w4 * (v1 + 1) ≤ 10 * s4 * dm4 := by
  have h := le5_sound d0 v1 dt e3 zp (mul5 (sc5 36 pA_w4) pA_a0) (mul5 (sc5 10 pA_s4) pA_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_pA_s4, ev5_pA_w4, ev5_pA_dm4, ev5_pA_a0] at h
  exact h

private theorem polyA_Amp_j_jmin (d0 v1 dt e3 zp : Nat) :
    let t4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    36 * w4 * (t4 * (Mt4 + 8)) * (v1 + 1) + 20 * s4 * s4 * w4 ≤
      10 * s4 * (t4 * (Mt4 + 8)) * dm4 := by
  have h := le5_sound d0 v1 dt e3 zp
    (add5 (mul5 (mul5 (sc5 36 pA_w4) (mul5 pA_t4 (add5 pA_Mt4 (c5 8)))) pA_a0)
          (mul5 (mul5 (sc5 20 pA_s4) pA_s4) pA_w4))
    (mul5 (mul5 (sc5 10 pA_s4) (mul5 pA_t4 (add5 pA_Mt4 (c5 8)))) pA_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_c5, ev5_pA_t4, ev5_pA_s4, ev5_pA_Mt4, ev5_pA_w4, ev5_pA_dm4, ev5_pA_a0] at h
  exact h

private theorem polyA_Amp_Mt_t (d0 v1 dt e3 zp : Nat) :
    let t4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12
    let tm1_4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 8
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    36 * w4 * t4 * tm1_4 * (v1 + 1) + 20 * Mt4 * s4 * w4 ≤ 10 * Mt4 * s4 * t4 * dm4 := by
  have h := le5_sound d0 v1 dt e3 zp
    (add5 (mul5 (mul5 (mul5 (sc5 36 pA_w4) pA_t4) pA_tm1_4) pA_a0)
          (mul5 (mul5 (sc5 20 pA_Mt4) pA_s4) pA_w4))
    (mul5 (mul5 (mul5 (sc5 10 pA_Mt4) pA_s4) pA_t4) pA_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_pA_t4, ev5_pA_tm1_4, ev5_pA_s4, ev5_pA_Mt4, ev5_pA_w4, ev5_pA_dm4, ev5_pA_a0] at h
  exact h

private theorem polyA_Amp_Mt_lo (d0 v1 dt e3 zp : Nat) :
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    36 * w4 * (Mt4 + 8) * (Mt4 + 4) * (v1 + 1) + 20 * Mt4 * s4 * w4 ≤
      10 * Mt4 * s4 * (Mt4 + 8) * dm4 := by
  have h := le5_sound d0 v1 dt e3 zp
    (add5 (mul5 (mul5 (mul5 (sc5 36 pA_w4) (add5 pA_Mt4 (c5 8))) (add5 pA_Mt4 (c5 4))) pA_a0)
          (mul5 (mul5 (sc5 20 pA_Mt4) pA_s4) pA_w4))
    (mul5 (mul5 (mul5 (sc5 10 pA_Mt4) pA_s4) (add5 pA_Mt4 (c5 8))) pA_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_c5, ev5_pA_s4, ev5_pA_Mt4, ev5_pA_w4, ev5_pA_dm4, ev5_pA_a0] at h
  exact h

private theorem polyA_Base_t (d0 v1 dt e3 zp : Nat) :
    let tm1_4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 8
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let M4 := 6 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    let U4 := 4 * v1 + 4
    let beta4 := d0 * (Mt4 + 4 * d0 + 4)
    4 * tm1_4 * w4 * (v1 + 1) * U4 +
      12 * tm1_4 * w4 * ((v1 + 1) * dm4 + beta4) +
      12 * s4 * dm4 * M4 < 3 * tm1_4 * s4 * dm4 * dm4 := by
  have h := lt5_sound d0 v1 dt e3 zp
    (add5
      (add5 (mul5 (mul5 (mul5 (sc5 4 pA_tm1_4) pA_w4) pA_a0) pA_U4)
            (mul5 (mul5 (sc5 12 pA_tm1_4) pA_w4) (add5 (mul5 pA_a0 pA_dm4) pA_beta4)))
      (mul5 (mul5 (sc5 12 pA_s4) pA_dm4) pA_M4))
    (mul5 (mul5 (mul5 (sc5 3 pA_tm1_4) pA_s4) pA_dm4) pA_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_pA_tm1_4, ev5_pA_s4, ev5_pA_M4, ev5_pA_w4, ev5_pA_dm4,
    ev5_pA_U4, ev5_pA_a0, ev5_pA_beta4] at h
  exact h

private def pY_A : P5 := add5 (add5 pA_Mt4 (c5 8)) (sc5 4 v0)
private def pW0_A : P5 := add5 (mul5 (sc5 12 pA_w4) (add5 (mul5 pA_a0 pA_dm4) pA_beta4))
                               (mul5 (mul5 (sc5 4 pA_w4) pA_a0) pA_U4)
private def ptY_A : P5 := mul5 pA_t4 pY_A
private def lhs_bjA : P5 :=
  add5 (add5 (mul5 ptY_A pW0_A) (mul5 (mul5 (sc5 12 pA_s4) pA_s4) (mul5 pA_dm4 pA_dm4)))
       (mul5 (mul5 (sc5 3 pA_dm4) pA_M4) (add5 (mul5 (mul5 pA_t4 pY_A) pY_A) (mul5 (sc5 4 pA_s4) pA_s4)))
private def rhs_bjA : P5 :=
  add5 (add5 (mul5 (sc5 4 pA_s4) pW0_A)
             (mul5 (mul5 (mul5 (sc5 3 pA_t4) pY_A) pA_s4) (mul5 pA_dm4 pA_dm4)))
       (mul5 (mul5 (mul5 (sc5 3 pA_dm4) pA_M4) pA_s4) ptY_A)
private theorem chk_bjA : lt5 lhs_bjA rhs_bjA = true := rfl

private theorem polyA_Base_jmin (d0 v1 dt e3 zp : Nat) :
    let t4 := 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12
    let s4 := 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18
    let M4 := 6 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    let Mt4 := 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10
    let w4 := 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44
    let dm4 := 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22
    let U4 := 4 * v1 + 4
    let beta4 := d0 * (Mt4 + 4 * d0 + 4)
    let Y4 := Mt4 + 8 + 4 * d0
    let W0 := 12 * w4 * ((v1 + 1) * dm4 + beta4) + 4 * w4 * (v1 + 1) * U4
    t4 * Y4 * W0 + 12 * s4 * s4 * (dm4 * dm4) + 3 * dm4 * M4 * (t4 * Y4 * Y4 + 4 * s4 * s4) <
      4 * s4 * W0 + 3 * t4 * Y4 * s4 * (dm4 * dm4) + 3 * dm4 * M4 * s4 * (t4 * Y4) := by
  have h := lt5_sound d0 v1 dt e3 zp lhs_bjA rhs_bjA chk_bjA
  simp only [lhs_bjA, rhs_bjA, ptY_A, pW0_A, pY_A, ev5_add, ev5_mul, ev5_sc5, ev5_c5, ev5_v0,
    ev5_pA_t4, ev5_pA_s4, ev5_pA_M4, ev5_pA_Mt4, ev5_pA_w4, ev5_pA_dm4, ev5_pA_U4, ev5_pA_a0, ev5_pA_beta4] at h
  exact h

private theorem polyB_r1 (r1 u dt e3 zp : Nat) :
    let Mt4 := 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    4 * w4 < (Mt4 + 8) * dm4 := by
  have h := lt5_sound r1 u dt e3 zp (sc5 4 pB_w4) (mul5 (add5 pB_Mt4 (c5 8)) pB_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_c5, ev5_pB_Mt4, ev5_pB_w4, ev5_pB_dm4] at h
  exact h

private theorem polyB_jdm_gt_w (r1 u dt e3 zp : Nat) :
    let t4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let Mt4 := 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    4 * s4 * w4 < t4 * (Mt4 + 8) * dm4 := by
  have h := lt5_sound r1 u dt e3 zp (mul5 (sc5 4 pB_s4) pB_w4)
    (mul5 (mul5 pB_t4 (add5 pB_Mt4 (c5 8))) pB_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_c5, ev5_pB_t4, ev5_pB_s4, ev5_pB_Mt4, ev5_pB_w4, ev5_pB_dm4] at h
  exact h

private theorem polyB_B1_t (r1 u dt e3 zp : Nat) :
    let t4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14
    let tm1_4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 10
    let rm1_4 := 4 * r1 + 4
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    w4 * tm1_4 * rm1_4 + 4 * dm4 * w4 < t4 * dm4 * dm4 := by
  have h := lt5_sound r1 u dt e3 zp
    (add5 (mul5 (mul5 pB_w4 pB_tm1_4) pB_rm1_4) (mul5 (sc5 4 pB_dm4) pB_w4))
    (mul5 (mul5 pB_t4 pB_dm4) pB_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_pB_t4, ev5_pB_tm1_4, ev5_pB_rm1_4, ev5_pB_w4, ev5_pB_dm4] at h
  exact h

private def lhs_B1jB : P5 :=
  add5 (mul5 (sc5 4 pB_w4) (mul5 pB_t4 (add5 pB_Mt4 (c5 8)))) (mul5 (mul5 (sc5 4 pB_s4) pB_dm4) pB_w4)
private def rhs_B1jB : P5 :=
  add5 (mul5 (mul5 (mul5 pB_t4 (add5 pB_Mt4 (c5 8))) pB_dm4) pB_dm4) (mul5 (sc5 16 pB_w4) pB_s4)
private theorem chk_B1jB : lt5 lhs_B1jB rhs_B1jB = true := rfl

private theorem polyB_B1_jmin (r1 u dt e3 zp : Nat) :
    let t4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let Mt4 := 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    4 * w4 * (t4 * (Mt4 + 8)) + 4 * s4 * dm4 * w4 <
      t4 * (Mt4 + 8) * dm4 * dm4 + 16 * w4 * s4 := by
  have h := lt5_sound r1 u dt e3 zp lhs_B1jB rhs_B1jB chk_B1jB
  simp only [lhs_B1jB, rhs_B1jB, ev5_add, ev5_mul, ev5_sc5, ev5_c5,
    ev5_pB_t4, ev5_pB_s4, ev5_pB_Mt4, ev5_pB_w4, ev5_pB_dm4] at h
  exact h

private theorem polyB_Amp_j_asym (r1 u dt e3 zp : Nat) :
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    36 * w4 * (r1 + 1) ≤ 10 * s4 * dm4 := by
  have h := le5_sound r1 u dt e3 zp (mul5 (sc5 36 pB_w4) pB_a0) (mul5 (sc5 10 pB_s4) pB_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_pB_s4, ev5_pB_w4, ev5_pB_dm4, ev5_pB_a0] at h
  exact h

private theorem polyB_Amp_j_jmin (r1 u dt e3 zp : Nat) :
    let t4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let Mt4 := 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    36 * w4 * (t4 * (Mt4 + 8)) * (r1 + 1) + 20 * s4 * s4 * w4 ≤
      10 * s4 * (t4 * (Mt4 + 8)) * dm4 := by
  have h := le5_sound r1 u dt e3 zp
    (add5 (mul5 (mul5 (sc5 36 pB_w4) (mul5 pB_t4 (add5 pB_Mt4 (c5 8)))) pB_a0)
          (mul5 (mul5 (sc5 20 pB_s4) pB_s4) pB_w4))
    (mul5 (mul5 (sc5 10 pB_s4) (mul5 pB_t4 (add5 pB_Mt4 (c5 8)))) pB_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_c5, ev5_pB_t4, ev5_pB_s4, ev5_pB_Mt4, ev5_pB_w4, ev5_pB_dm4, ev5_pB_a0] at h
  exact h

private theorem polyB_Amp_Mt_t (r1 u dt e3 zp : Nat) :
    let t4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14
    let tm1_4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 10
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let Mt4 := 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    36 * w4 * t4 * tm1_4 * (r1 + 1) + 20 * Mt4 * s4 * w4 ≤ 10 * Mt4 * s4 * t4 * dm4 := by
  have h := le5_sound r1 u dt e3 zp
    (add5 (mul5 (mul5 (mul5 (sc5 36 pB_w4) pB_t4) pB_tm1_4) pB_a0)
          (mul5 (mul5 (sc5 20 pB_Mt4) pB_s4) pB_w4))
    (mul5 (mul5 (mul5 (sc5 10 pB_Mt4) pB_s4) pB_t4) pB_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_pB_t4, ev5_pB_tm1_4, ev5_pB_s4, ev5_pB_Mt4, ev5_pB_w4, ev5_pB_dm4, ev5_pB_a0] at h
  exact h

private theorem polyB_Amp_Mt_lo (r1 u dt e3 zp : Nat) :
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let Mt4 := 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    36 * w4 * (Mt4 + 8) * (Mt4 + 4) * (r1 + 1) + 20 * Mt4 * s4 * w4 ≤
      10 * Mt4 * s4 * (Mt4 + 8) * dm4 := by
  have h := le5_sound r1 u dt e3 zp
    (add5 (mul5 (mul5 (mul5 (sc5 36 pB_w4) (add5 pB_Mt4 (c5 8))) (add5 pB_Mt4 (c5 4))) pB_a0)
          (mul5 (mul5 (sc5 20 pB_Mt4) pB_s4) pB_w4))
    (mul5 (mul5 (mul5 (sc5 10 pB_Mt4) pB_s4) (add5 pB_Mt4 (c5 8))) pB_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_c5, ev5_pB_s4, ev5_pB_Mt4, ev5_pB_w4, ev5_pB_dm4, ev5_pB_a0] at h
  exact h

private theorem polyB_Base_t (r1 u dt e3 zp : Nat) :
    let tm1_4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 10
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let M4 := 11 * r1 + 5 * u + 22 * dt + 11 * e3 + 5 * zp + 27
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    let U4 := 4 * r1 + 4 * u + 8
    4 * tm1_4 * w4 * (r1 + 1) * U4 +
      12 * tm1_4 * w4 * (r1 + 1) * dm4 +
      12 * s4 * dm4 * M4 < 3 * tm1_4 * s4 * dm4 * dm4 := by
  have h := lt5_sound r1 u dt e3 zp
    (add5
      (add5 (mul5 (mul5 (mul5 (sc5 4 pB_tm1_4) pB_w4) pB_a0) pB_U4)
            (mul5 (mul5 (mul5 (sc5 12 pB_tm1_4) pB_w4) pB_a0) pB_dm4))
      (mul5 (mul5 (sc5 12 pB_s4) pB_dm4) pB_M4))
    (mul5 (mul5 (mul5 (sc5 3 pB_tm1_4) pB_s4) pB_dm4) pB_dm4) rfl
  simp only [ev5_add, ev5_sc5, ev5_mul, ev5_pB_tm1_4, ev5_pB_s4, ev5_pB_M4, ev5_pB_w4, ev5_pB_dm4, ev5_pB_U4, ev5_pB_a0] at h
  exact h

private def pY_B : P5 := add5 pB_Mt4 (c5 8)
private def pW0_B : P5 := add5 (mul5 (mul5 (sc5 12 pB_w4) pB_a0) pB_dm4)
                               (mul5 (mul5 (sc5 4 pB_w4) pB_a0) pB_U4)
private def ptY_B : P5 := mul5 pB_t4 pY_B
private def lhs_bjB : P5 :=
  add5 (add5 (mul5 ptY_B pW0_B) (mul5 (mul5 (sc5 12 pB_s4) pB_s4) (mul5 pB_dm4 pB_dm4)))
       (mul5 (mul5 (sc5 3 pB_dm4) pB_M4) (add5 (mul5 (mul5 pB_t4 pY_B) pY_B) (mul5 (sc5 4 pB_s4) pB_s4)))
private def rhs_bjB : P5 :=
  add5 (add5 (mul5 (sc5 4 pB_s4) pW0_B)
             (mul5 (mul5 (mul5 (sc5 3 pB_t4) pY_B) pB_s4) (mul5 pB_dm4 pB_dm4)))
       (mul5 (mul5 (mul5 (sc5 3 pB_dm4) pB_M4) pB_s4) ptY_B)
private theorem chk_bjB : lt5 lhs_bjB rhs_bjB = true := rfl

private theorem polyB_Base_jmin (r1 u dt e3 zp : Nat) :
    let t4 := 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14
    let s4 := 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21
    let M4 := 11 * r1 + 5 * u + 22 * dt + 11 * e3 + 5 * zp + 27
    let Mt4 := 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13
    let w4 := 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50
    let dm4 := 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23
    let U4 := 4 * r1 + 4 * u + 8
    let Y4 := Mt4 + 8
    let W0 := 12 * w4 * (r1 + 1) * dm4 + 4 * w4 * (r1 + 1) * U4
    t4 * Y4 * W0 + 12 * s4 * s4 * (dm4 * dm4) + 3 * dm4 * M4 * (t4 * Y4 * Y4 + 4 * s4 * s4) <
      4 * s4 * W0 + 3 * t4 * Y4 * s4 * (dm4 * dm4) + 3 * dm4 * M4 * s4 * (t4 * Y4) := by
  have h := lt5_sound r1 u dt e3 zp lhs_bjB rhs_bjB chk_bjB
  simp only [lhs_bjB, rhs_bjB, ptY_B, pW0_B, pY_B, ev5_add, ev5_mul, ev5_sc5, ev5_c5,
    ev5_pB_t4, ev5_pB_s4, ev5_pB_M4, ev5_pB_Mt4, ev5_pB_w4, ev5_pB_dm4, ev5_pB_U4, ev5_pB_a0] at h
  exact h

private theorem poly_r1_A0 (dt e3 zp : Nat) :
    let Mt4 := 14 * dt + 5 * e3 + 3 * zp + 5
    let w4 := 44 * dt + 22 * e3 + 10 * zp + 22
    let dm4 := 22 * dt + 11 * e3 + 5 * zp + 11
    4 * w4 < (Mt4 + 8) * dm4 := by
  have h := lt5_sound 0 0 dt e3 zp (sc5 4 pA0_w4) (mul5 (add5 pA0_Mt4 (c5 8)) pA0_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_c5, pA0_Mt4, pA0_w4, pA0_dm4, ev5_lin5] at h
  simpa using h

private theorem poly_r1_B0 (u dt e3 zp : Nat) :
    let Mt4 := 3 * u + 14 * dt + 5 * e3 + 3 * zp + 8
    let w4 := 6 * u + 44 * dt + 22 * e3 + 10 * zp + 28
    let dm4 := 1 * u + 22 * dt + 11 * e3 + 5 * zp + 12
    4 * w4 < (Mt4 + 8) * dm4 := by
  have h := lt5_sound 0 u dt e3 zp (sc5 4 pB0_w4) (mul5 (add5 pB0_Mt4 (c5 8)) pB0_dm4) rfl
  simp only [ev5_sc5, ev5_mul, ev5_add, ev5_c5, pB0_Mt4, pB0_w4, pB0_dm4, ev5_lin5] at h
  simpa using h

private theorem cert_inner_jmin (dm M t Y s K W0 : Nat)
    (hWK : W0 + K = 3 * s * dm * dm)
    (h_bj : t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s) <
      s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y) :
    3 * dm * M * t * Y * Y + s * (K + 3 * dm * M * s) < (K + 3 * dm * M * s) * (t * Y) := by
  have hsK : s * (W0 + K) = 3 * s * s * dm * dm := by rw [hWK]; grind
  have hKW : (W0 + K) * (t * Y) = 3 * t * Y * s * dm * dm := by rw [hWK]; grind
  have hsW : s * (K + 3 * dm * M * s) + s * W0 = 3 * s * s * dm * dm + 3 * dm * M * (s * s) := by
    calc s * (K + 3 * dm * M * s) + s * W0
        = s * (W0 + K) + 3 * dm * M * (s * s) := by grind
      _ = 3 * s * s * dm * dm + 3 * dm * M * (s * s) := by rw [hsK]
  have hKWt : (K + 3 * dm * M * s) * (t * Y) + t * Y * W0 = 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y := by
    calc (K + 3 * dm * M * s) * (t * Y) + t * Y * W0
        = (W0 + K) * (t * Y) + 3 * dm * M * s * t * Y := by grind
      _ = 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y := by rw [hKW]
  have h1 : (3 * dm * M * t * Y * Y + s * (K + 3 * dm * M * s)) + (t * Y * W0 + s * W0) =
      t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s) := by
    have ha : 3 * dm * M * (t * Y * Y + s * s) = 3 * dm * M * t * Y * Y + 3 * dm * M * (s * s) := by
      rw [Nat.mul_add]
      have h1a : 3 * dm * M * (t * Y * Y) = 3 * dm * M * t * Y * Y := by grind
      rw [h1a]
    rw [ha]
    omega
  have h2 : (K + 3 * dm * M * s) * (t * Y) + (t * Y * W0 + s * W0) =
      s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y := by
    have ha : (K + 3 * dm * M * s) * (t * Y) + (t * Y * W0 + s * W0) =
        ((K + 3 * dm * M * s) * (t * Y) + t * Y * W0) + s * W0 := (Nat.add_assoc _ _ _).symm
    rw [ha, hKWt]
    omega
  omega

private theorem cert_base_t_quad (K t dm M s : Nat) (ht : 1 ≤ t)
    (h3 : 3 * dm * M * s < (t - 1) * K) :
    (3 * dm * M * s) * t * t + t * (K + 3 * dm * M * s) < t * (K + 3 * dm * M * s) * t := by
  have htm1 : (t - 1) + 1 = t := by omega
  have ht_pos : 0 < t := by omega
  have hm := Nat.mul_lt_mul_of_pos_left h3 ht_pos
  have hL : (3 * dm * M * s) * t * t + t * (K + 3 * dm * M * s) =
      t * (3 * dm * M * s) + t * K + t * (3 * dm * M * s) * t := by grind
  have hR : t * (K + 3 * dm * M * s) * t = t * ((t - 1) * K) + t * K + t * (3 * dm * M * s) * t := by
    calc t * (K + 3 * dm * M * s) * t
        = t * ((t - 1 + 1) * K + 3 * dm * M * s * t) := by rw [htm1]; grind
      _ = t * ((t - 1) * K) + t * K + t * (3 * dm * M * s) * t := by grind
  omega

private theorem cert_hid_base (t tmj s' st s α v j jm1 dm M remW w U_gap β W0 K Δst : Nat)
    (h2 : s' + st = s) (h3 : α + st = v) (h4 : jm1 + 1 = j) (h5 : w = dm + M)
    (h6 : remW + M = jm1 * dm) (h7 : W0 + K = 3 * s * dm * dm)
    (h8 : s * tmj + Δst = t * st) (htm : tmj + j = t)
    (hW0 : W0 = 3 * w * (v * dm + β) + w * v * U_gap) :
    t * (3 * s' * dm * remW) + (3 * dm * M * s * j * j + t * (K + 3 * dm * M * s)) =
      t * (w * jm1 * α * U_gap + 3 * w * jm1 * (α * dm + β)) + t * (K + 3 * dm * M * s) * j +
      Δst * (3 * j * dm * M + jm1 * w * U_gap) + s * tmj * jm1 * w * U_gap := by
  subst htm h4 h2 h3 h5 hW0
  let W0v := 3 * (dm + M) * ((α + st) * dm + β) + (dm + M) * (α + st) * U_gap
  let C := 3 * (jm1 + 1) * dm * M + jm1 * (dm + M) * U_gap
  let BUF := (tmj + (jm1 + 1)) * W0v * jm1 + (tmj + (jm1 + 1)) * (3 * s' * dm * M) + (s' + st) * tmj * C
  have hLHS :
      (tmj + (jm1 + 1)) * (3 * s' * dm * remW) +
      (3 * dm * M * (s' + st) * (jm1 + 1) * (jm1 + 1) + (tmj + (jm1 + 1)) * (K + 3 * dm * M * (s' + st))) + BUF =
      (tmj + (jm1 + 1)) * K +
      ((tmj + (jm1 + 1)) * (3 * s' * dm * (jm1 * dm)) +
       3 * dm * M * (s' + st) * (jm1 + 1) * (jm1 + 1) +
       (tmj + (jm1 + 1)) * (3 * dm * M * (s' + st)) +
       (tmj + (jm1 + 1)) * W0v * jm1 + (s' + st) * tmj * C) := by
    have hrem_exp : (tmj + (jm1 + 1)) * (3 * s' * dm * remW) + (tmj + (jm1 + 1)) * (3 * s' * dm * M) =
        (tmj + (jm1 + 1)) * (3 * s' * dm * (jm1 * dm)) := by
      have : 3 * s' * dm * remW + 3 * s' * dm * M = 3 * s' * dm * (remW + M) := (Nat.mul_add _ _ _).symm
      rw [← Nat.mul_add, this, h6]
    dsimp only [BUF]
    grind
  have hRHS :
      ((tmj + (jm1 + 1)) * ((dm + M) * jm1 * α * U_gap + 3 * (dm + M) * jm1 * (α * dm + β)) +
       (tmj + (jm1 + 1)) * (K + 3 * dm * M * (s' + st)) * (jm1 + 1) +
       Δst * C + (s' + st) * tmj * jm1 * (dm + M) * U_gap) + BUF =
      (tmj + (jm1 + 1)) * K +
      ((tmj + (jm1 + 1)) * ((dm + M) * jm1 * α * U_gap + 3 * (dm + M) * jm1 * (α * dm + β)) +
       (tmj + (jm1 + 1)) * (3 * (s' + st) * dm * dm) * jm1 +
       (tmj + (jm1 + 1)) * (3 * dm * M * (s' + st)) * (jm1 + 1) +
       ((tmj + (jm1 + 1)) * st) * C + (s' + st) * tmj * jm1 * (dm + M) * U_gap +
       (tmj + (jm1 + 1)) * (3 * s' * dm * M)) := by
    have hWK_exp : (tmj + (jm1 + 1)) * K * jm1 + (tmj + (jm1 + 1)) * W0v * jm1 =
        (tmj + (jm1 + 1)) * (3 * (s' + st) * dm * dm) * jm1 := by
      calc (tmj + (jm1 + 1)) * K * jm1 + (tmj + (jm1 + 1)) * W0v * jm1
          = (tmj + (jm1 + 1)) * (W0v + K) * jm1 := by grind
        _ = (tmj + (jm1 + 1)) * (3 * (s' + st) * dm * dm) * jm1 := by rw [h7]
    have hD_exp : Δst * C + (s' + st) * tmj * C = ((tmj + (jm1 + 1)) * st) * C := by
      rw [← Nat.add_mul, Nat.add_comm Δst _, h8]
    dsimp only [BUF]
    grind
  have hpoly :
      ((tmj + (jm1 + 1)) * (3 * s' * dm * (jm1 * dm)) +
       3 * dm * M * (s' + st) * (jm1 + 1) * (jm1 + 1) +
       (tmj + (jm1 + 1)) * (3 * dm * M * (s' + st)) +
       (tmj + (jm1 + 1)) * W0v * jm1 + (s' + st) * tmj * C) =
      ((tmj + (jm1 + 1)) * ((dm + M) * jm1 * α * U_gap + 3 * (dm + M) * jm1 * (α * dm + β)) +
       (tmj + (jm1 + 1)) * (3 * (s' + st) * dm * dm) * jm1 +
       (tmj + (jm1 + 1)) * (3 * dm * M * (s' + st)) * (jm1 + 1) +
       ((tmj + (jm1 + 1)) * st) * C + (s' + st) * tmj * jm1 * (dm + M) * U_gap +
       (tmj + (jm1 + 1)) * (3 * s' * dm * M)) := by
    dsimp only [W0v, C]
    grind
  have heq_buf :
      (tmj + (jm1 + 1)) * (3 * s' * dm * remW) +
      (3 * dm * M * (s' + st) * (jm1 + 1) * (jm1 + 1) + (tmj + (jm1 + 1)) * (K + 3 * dm * M * (s' + st))) + BUF =
      ((tmj + (jm1 + 1)) * ((dm + M) * jm1 * α * U_gap + 3 * (dm + M) * jm1 * (α * dm + β)) +
       (tmj + (jm1 + 1)) * (K + 3 * dm * M * (s' + st)) * (jm1 + 1) +
       Δst * C + (s' + st) * tmj * jm1 * (dm + M) * U_gap) + BUF := by
    rw [hLHS, hRHS, hpoly]
  exact Nat.add_right_cancel heq_buf

private theorem case3_11k_core_from_certs
    (t s ℓ M w dm d0 r st j v : Nat)
    (ht2 : 2 ≤ t) (htM : t < M) (hs : s > 1)
    (hr : r = t + s - M) (hr_ge : 1 ≤ r) (hr_le : r < s)
    (hw_dm : w = dm + M)
    (hv : v = r - 1 - d0) (_hv_pos : 1 ≤ v) (hd0r : d0 + 1 < r)
    (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t)
    (h_jdm : s * w < t * (M - t + 2) * dm)
    (h_B1_t : w * (t - 1) * (r - 1) + dm * w < t * dm * dm)
    (h_B1_jmin : w * t * (M - t + 2) + s * dm * w < t * (M - t + 2) * dm * dm + w * s)
    (h_Amp_j_asym : 9 * w * v ≤ 10 * s * dm)
    (h_Amp_j_jmin : 9 * w * t * (M - t + 2) * v + 5 * s * s * w ≤ 10 * s * t * (M - t + 2) * dm)
    (h_Amp_Mt_t : 9 * w * t * (t - 1) * v + 5 * (M - t) * s * w ≤ 10 * (M - t) * s * t * dm)
    (h_Amp_Mt_lo : 9 * w * (M - t + 2) * (M - t + 1) * v + 5 * (M - t) * s * w ≤ 10 * (M - t) * s * (M - t + 2) * dm)
    (h_Base_t : (t - 1) * w * v * (ℓ - 1 - dm) + 3 * (t - 1) * w * (v * dm + (M - t + 1 + d0) * d0) + 3 * s * dm * M < 3 * (t - 1) * s * dm * dm)
    (h_Base_jmin :
      let Mt := M - t
      let Y := Mt + 2 + d0
      let β := (Mt + 1 + d0) * d0
      let W0 := 3 * w * (v * dm + β) + w * v * (ℓ - 1 - dm)
      t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s) <
        s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y) :
    let r' := r - st
    let s' := s - st
    let β := (M - t + 1 + d0) * d0
    let m_step := min (M - t) (j - 1)
    let U_gap := ℓ - 1 - dm
    (2 ≤ r' →
      w < j * dm ∧
      w * (j - 1) * (r' - 1) + dm * w < j * dm * dm) ∧
    (d0 + 2 ≤ r' →
      let α := r' - 1 - d0
      let A := s' * (2 * j * dm - w)
      let B_j := s' * dm * (j * dm - w) - w * (j - 1) * (α * dm + β)
      let C_j := w * (j - 1) * α
      9 * (j * C_j) ≤ 5 * m_step * A ∧
      C_j * U_gap < 3 * B_j) := by
  intro r' s' β m_step U_gap
  let Mt := M - t
  have hMt_pos : 1 ≤ Mt := by dsimp only [Mt]; omega
  change s * w < t * (Mt + 2) * dm at h_jdm
  change w * t * (Mt + 2) + s * dm * w < t * (Mt + 2) * dm * dm + w * s at h_B1_jmin
  change 9 * w * t * (Mt + 2) * v + 5 * s * s * w ≤ 10 * s * t * (Mt + 2) * dm at h_Amp_j_jmin
  change 9 * w * t * (t - 1) * v + 5 * Mt * s * w ≤ 10 * Mt * s * t * dm at h_Amp_Mt_t
  change 9 * w * (Mt + 2) * (Mt + 1) * v + 5 * Mt * s * w ≤ 10 * Mt * s * (Mt + 2) * dm at h_Amp_Mt_lo
  constructor
  · intro hr'2
    have h_sj : t * (Mt + 2) ≤ s * j := by
      have h1 : t * st ≤ t * (r - 2) := Nat.mul_le_mul_left t (by dsimp only [r'] at hr'2; omega)
      have h2 : s * (t - j) ≤ t * (r - 2) := Nat.le_trans h_tst h1
      have htj : t * s = s * j + s * (t - j) := by
        rw [Nat.mul_comm t s, ← Nat.mul_add]; congr 1; omega
      have htr_le_ts : t * (r - 2) ≤ t * s := Nat.mul_le_mul_left t (by omega)
      have hsj' : t * (s - (r - 2)) ≤ s * j := by
        have h3 : s * (t - j) + t * (s - (r - 2)) ≤ t * s := by
          rw [Nat.mul_sub_left_distrib t s (r - 2)]
          omega
        omega
      have hsm : s - (r - 2) = Mt + 2 := by dsimp only [Mt]; omega
      rw [hsm] at hsj'
      exact hsj'
    have hw_jdm : w < j * dm := by
      have hmul : s * w < s * (j * dm) := by
        have h1 : t * (Mt + 2) * dm ≤ s * j * dm := Nat.mul_le_mul_right dm h_sj
        have h2 : s * j * dm = s * (j * dm) := Nat.mul_assoc _ _ _
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    refine ⟨hw_jdm, ?_⟩
    have hQuad : (w * s) * j * j + w * t * (Mt + 1 + dm) <
        (t * dm * dm + w * (s + t * (Mt + 1))) * j := by
      apply concave_quad_nat_lt s j (t * (Mt + 2)) t (w * s) (t * dm * dm + w * (s + t * (Mt + 1)))
          (w * t * (Mt + 1 + dm)) (by omega) h_sj hjt
      · have hm := Nat.mul_lt_mul_of_pos_left h_B1_jmin (Nat.mul_pos (by omega : 0 < s) (by omega : 0 < t))
        change s * t * (w * t * (Mt + 2) + s * dm * w) < s * t * (t * (Mt + 2) * dm * dm + w * s) at hm
        have hL_eq : w * s * (t * (Mt + 2)) * (t * (Mt + 2)) + s * s * (w * t * (Mt + 1 + dm)) =
            s * t * (w * t * (Mt + 2) + s * dm * w) +
            w * s * t * t * (Mt + 2) * (Mt + 1) + s * s * w * t * (Mt + 1) := by
          grind
        have hR_eq : s * (t * dm * dm + w * (s + t * (Mt + 1))) * (t * (Mt + 2)) =
            s * t * (t * (Mt + 2) * dm * dm + w * s) +
            w * s * t * t * (Mt + 2) * (Mt + 1) + s * s * w * t * (Mt + 1) := by
          grind
        omega
      · have hm := Nat.mul_lt_mul_of_pos_left h_B1_t (by omega : 0 < t)
        have hrm : r - 1 + (Mt + 1) = s := by dsimp only [Mt]; omega
        have htm1 : (t - 1) + 1 = t := by omega
        have hL_eq : w * s * t * t + w * t * (Mt + 1 + dm) =
            t * (w * (t - 1) * (r - 1) + dm * w) + w * t * t * (Mt + 1) + w * t * (r - 1 + (Mt + 1)) := by
          have : w * s * t * t = w * ((t - 1) + 1) * (r - 1 + (Mt + 1)) * t := by
            rw [htm1, hrm]; grind
          rw [this]; grind
        have hR_eq : (t * dm * dm + w * (s + t * (Mt + 1))) * t =
            t * (t * dm * dm) + w * t * t * (Mt + 1) + w * t * (r - 1 + (Mt + 1)) := by
          rw [← hrm]; grind
        omega
    have htr1 : t * (r' - 1) + t * (Mt + 1) ≤ s * j := by
      have h1 : t * st ≤ t * (r - 2) := Nat.mul_le_mul_left t (by dsimp only [r'] at hr'2; omega)
      have h2 : t * (r' - 1) = t * (r - 1) - t * st := by
        dsimp only [r']
        have hsub : st ≤ r - 1 := by omega
        have heq : r - st - 1 = (r - 1) - st := by omega
        rw [heq, Nat.mul_sub_left_distrib]
      have htj : t * s = s * j + s * (t - j) := by rw [Nat.mul_comm t s, ← Nat.mul_add]; congr 1; omega
      have hms : s - (r - 1) = Mt + 1 := by dsimp only [Mt]; omega
      have htr_le_ts : t * (r - 1) ≤ t * s := Nat.mul_le_mul_left t (by omega)
      have htr_le : t * (r - 1) + t * (Mt + 1) = t * s := by
        rw [← Nat.mul_add, ← hms, Nat.add_comm (r - 1) (s - (r - 1)), Nat.sub_add_cancel (by omega)]
      have hst_le_tr : t * st ≤ t * (r - 1) := Nat.mul_le_mul_left t (by omega)
      have h2' : t * (r' - 1) + t * st = t * (r - 1) := by omega
      have htst_le : s * (t - j) ≤ t * st := h_tst
      omega
    have hmul_step : t * (w * (j - 1) * (r' - 1) + dm * w) ≤
        w * (j - 1) * (s * j - t * (Mt + 1)) + t * dm * w := by
      have h1 : w * (j - 1) * (t * (r' - 1)) ≤ w * (j - 1) * (s * j - t * (Mt + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : t * (w * (j - 1) * (r' - 1) + dm * w) = w * (j - 1) * (t * (r' - 1)) + t * dm * w := by grind
      omega
    have hrhs_lt : w * (j - 1) * (s * j - t * (Mt + 1)) + t * dm * w < t * (j * dm * dm) := by
      let rem := s * j - t * (Mt + 1)
      have hrem : rem + t * (Mt + 1) = s * j := by dsimp only [rem]; omega
      have hj1 : (j - 1) + 1 = j := by omega
      have hL_q : (w * (j - 1) * rem + t * dm * w) + (w * j * t * (Mt + 1) + w * s * j + w * t * (Mt + 1)) =
          (w * s * j * j + w * t * (Mt + 1 + dm)) + w * t * (Mt + 1) := by
        have hx1 : w * (j - 1) * rem + w * (j - 1) * (t * (Mt + 1)) = w * (j - 1) * s * j := by
          rw [← Nat.mul_add, hrem]; grind
        have hjw : w * j * t * (Mt + 1) = w * (j - 1) * (t * (Mt + 1)) + w * t * (Mt + 1) := by
          have h1 : w * j = w * (j - 1) + w := by
            have : w * ((j - 1) + 1) = w * (j - 1) + w := by rw [Nat.mul_add, Nat.mul_one]
            rwa [hj1] at this
          rw [h1]; grind
        have hjs : w * (j - 1) * s * j + w * s * j = w * s * j * j := by
          have : w * s * j * j = w * s * ((j - 1) + 1) * j := by rw [hj1]
          rw [this]; grind
        rw [hjw]
        have hre : (w * (j - 1) * rem + t * dm * w) +
            (w * (j - 1) * (t * (Mt + 1)) + w * t * (Mt + 1) + w * s * j + w * t * (Mt + 1)) =
            (w * (j - 1) * rem + w * (j - 1) * (t * (Mt + 1))) + w * s * j + t * dm * w +
            w * t * (Mt + 1) + w * t * (Mt + 1) := by grind
        rw [hre, hx1, hjs]; grind
      have hR_q : t * (j * dm * dm) + (w * j * t * (Mt + 1) + w * s * j + w * t * (Mt + 1)) =
          (t * dm * dm + w * (s + t * (Mt + 1))) * j + w * t * (Mt + 1) := by
        grind
      dsimp only [rem] at hL_q
      omega
    have hmul_full : t * (w * (j - 1) * (r' - 1) + dm * w) < t * (j * dm * dm) := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul_full
  · intro hr'd0 α A B_j C_j
    have h_sjY : t * (Mt + 2 + d0) ≤ s * j := by
      have h1 : t * st ≤ t * (r - d0 - 2) := Nat.mul_le_mul_left t (by dsimp only [r'] at hr'd0; omega)
      have h2 : s * (t - j) ≤ t * (r - d0 - 2) := Nat.le_trans h_tst h1
      have htj : t * s = s * j + s * (t - j) := by rw [Nat.mul_comm t s, ← Nat.mul_add]; congr 1; omega
      have htr_le_ts : t * (r - d0 - 2) ≤ t * s := Nat.mul_le_mul_left t (by omega)
      have hms : s - (r - d0 - 2) = Mt + 2 + d0 := by dsimp only [Mt]; omega
      have h3 : t * (s - (r - d0 - 2)) ≤ s * j := by
        have hsub : r - d0 - 2 ≤ s := by omega
        have : s * (t - j) + t * (s - (r - d0 - 2)) ≤ t * s := by
          rw [Nat.mul_sub_left_distrib t s (r - d0 - 2)]; omega
        omega
      rw [hms] at h3; exact h3
    have h_r2' : 2 ≤ r' := by omega
    have hw_jdm : w < j * dm := by
      have h1 : t * (Mt + 2) * dm ≤ t * (Mt + 2 + d0) * dm :=
        Nat.mul_le_mul_right dm (Nat.mul_le_mul_left t (by omega))
      have h2 : t * (Mt + 2 + d0) * dm ≤ s * j * dm := Nat.mul_le_mul_right dm h_sjY
      have hmul : s * w < s * (j * dm) := by
        have ha : s * j * dm = s * (j * dm) := Nat.mul_assoc _ _ _
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- 1. Amp: 9 * (j * C_j) ≤ 5 * m_step * A
    have h_st_le_v : st ≤ v := by dsimp only [r'] at hr'd0; omega
    have h_alp_v : α + st = v := by dsimp only [α, r']; omega
    have h_s'_s : s' + st = s := by dsimp only [s']; omega
    have h_Amp_base : 9 * j * (j - 1) * w * v ≤ 5 * min Mt (j - 1) * s * (2 * j * dm - w) := by
      have h2dm : w ≤ 2 * j * dm := by
        have : j * dm ≤ 2 * (j * dm) := Nat.le_mul_of_pos_left _ (by omega)
        have hc : 2 * (j * dm) = 2 * j * dm := (Nat.mul_assoc _ _ _).symm
        omega
      by_cases hmj : j - 1 ≤ Mt
      · have hmin : min Mt (j - 1) = j - 1 := Nat.min_eq_right hmj
        rw [hmin]
        have hlin : 9 * w * j * v + 5 * s * w ≤ 10 * s * j * dm := by
          let dY := s * j - t * (Mt + 2)
          have hdY : t * (Mt + 2) + dY = s * j := by
            dsimp only [dY]
            have h1 : t * (Mt + 2) ≤ t * (Mt + 2 + d0) := Nat.mul_le_mul_left t (by omega)
            omega
          have hdY_mul := Nat.mul_le_mul_left dY h_Amp_j_asym
          have hcomb : dY * (9 * w * v) + (9 * w * t * (Mt + 2) * v + 5 * s * s * w) ≤
              dY * (10 * s * dm) + 10 * s * t * (Mt + 2) * dm := by omega
          have hL_eq : dY * (9 * w * v) + (9 * w * t * (Mt + 2) * v + 5 * s * s * w) =
              s * (9 * w * j * v + 5 * s * w) := by
            have : s * j = t * (Mt + 2) + dY := hdY.symm
            grind
          have hR_eq : dY * (10 * s * dm) + 10 * s * t * (Mt + 2) * dm = s * (10 * s * j * dm) := by
            have : s * j = t * (Mt + 2) + dY := hdY.symm
            grind
          exact Nat.le_of_mul_le_mul_left (by omega : s * (9 * w * j * v + 5 * s * w) ≤ s * (10 * s * j * dm)) (by omega)
        have hm := Nat.mul_le_mul_left (j - 1) hlin
        rw [Nat.mul_add] at hm
        have heq1 : (j - 1) * (9 * w * j * v) = 9 * j * (j - 1) * w * v := by grind
        have heq2 : (j - 1) * (10 * s * j * dm) = 5 * (j - 1) * s * (2 * j * dm) := by grind
        have heq3 : (j - 1) * (5 * s * w) = 5 * (j - 1) * s * w := by grind
        have hsub : 5 * (j - 1) * s * (2 * j * dm - w) + 5 * (j - 1) * s * w = 5 * (j - 1) * s * (2 * j * dm) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel h2dm]
        omega
      · have hmin : min Mt (j - 1) = Mt := Nat.min_eq_left (by omega)
        rw [hmin]
        have hj_lo : Mt + 2 ≤ j := by omega
        have hquad := concave_quad_nat_le 1 j (Mt + 2) t (9 * w * v) (10 * Mt * s * dm + 9 * w * v) (5 * Mt * s * w)
          (by omega) (by omega) hjt
          (by
            have h1 : 9 * w * v * (Mt + 2) * (Mt + 2) = 9 * w * (Mt + 2) * (Mt + 1) * v + 9 * w * (Mt + 2) * v := by
              grind
            have h2 : 1 * (10 * Mt * s * dm + 9 * w * v) * (Mt + 2) =
                10 * Mt * s * (Mt + 2) * dm + 9 * w * (Mt + 2) * v := by grind
            omega)
          (by
            have htm1 : (t - 1) + 1 = t := by omega
            have h1 : 9 * w * v * t * t = 9 * w * t * (t - 1) * v + 9 * w * v * t := by
              rw [← htm1]; grind
            have h2 : (10 * Mt * s * dm + 9 * w * v) * t = 10 * Mt * s * t * dm + 9 * w * v * t := by grind
            omega)
        have hj1 : (j - 1) + 1 = j := by omega
        have hL_eq : 9 * w * v * j * j + 5 * Mt * s * w = 9 * j * (j - 1) * w * v + 9 * w * v * j + 5 * Mt * s * w := by
          rw [← hj1]; grind
        have hR_eq : (10 * Mt * s * dm + 9 * w * v) * j = 5 * Mt * s * (2 * j * dm) + 9 * w * v * j := by grind
        have hsub : 5 * Mt * s * (2 * j * dm - w) + 5 * Mt * s * w = 5 * Mt * s * (2 * j * dm) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel h2dm]
        omega
    have hAmp : 9 * (j * C_j) ≤ 5 * m_step * A := by
      have hs'_pos : 0 < s' := by dsimp only [s']; omega
      have halp_s : s * α ≤ s' * v := by
        rw [← h_s'_s, ← h_alp_v, Nat.add_mul, Nat.mul_add]
        have halp_le_s' : α ≤ s' := by dsimp only [α, r', s']; omega
        have : st * α ≤ s' * st := by rw [Nat.mul_comm s' st]; exact Nat.mul_le_mul_left st halp_le_s'
        omega
      have hm1 := Nat.mul_le_mul_left s' h_Amp_base
      have hl_ge : s * (9 * (j * C_j)) ≤ s' * (9 * j * (j - 1) * w * v) := by
        have h1 : s * (9 * (j * C_j)) = 9 * j * (j - 1) * w * (s * α) := by dsimp only [C_j]; grind
        have h2 : s' * (9 * j * (j - 1) * w * v) = 9 * j * (j - 1) * w * (s' * v) := by grind
        rw [h1, h2]
        exact Nat.mul_le_mul_left _ halp_s
      have hr_eq : s' * (5 * min Mt (j - 1) * s * (2 * j * dm - w)) = s * (5 * m_step * A) := by
        dsimp only [m_step, Mt, A]; grind
      exact Nat.le_of_mul_le_mul_left (by omega : s * (9 * (j * C_j)) ≤ s * (5 * m_step * A)) (by omega)
    -- 2. Base: C_j * U_gap < 3 * B_j
    let Y := Mt + 2 + d0
    let W0 := 3 * w * (v * dm + β) + w * v * U_gap
    have hW0_lt : W0 < 3 * s * dm * dm := by
      have htm1_pos : 1 ≤ t - 1 := by omega
      have htm1_eq : (t - 1) * W0 + 3 * s * dm * M < (t - 1) * (3 * s * dm * dm) := by
        have h1 : (t - 1) * W0 = (t - 1) * w * v * (ℓ - 1 - dm) + 3 * (t - 1) * w * (v * dm + (M - t + 1 + d0) * d0) := by
          dsimp only [W0, U_gap, β]; grind
        have h2 : (t - 1) * (3 * s * dm * dm) = 3 * (t - 1) * s * dm * dm := by grind
        rw [h1, h2]; exact h_Base_t
      have hmul : (t - 1) * W0 < (t - 1) * (3 * s * dm * dm) := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    let K := 3 * s * dm * dm - W0
    have hWK : W0 + K = 3 * s * dm * dm := by dsimp only [K]; omega
    let C2 := 3 * dm * M * s
    let C0 := t * (K + 3 * dm * M * s)
    have hQuad_base : C2 * j * j + C0 < C0 * j := by
      apply concave_quad_nat_lt s j (t * Y) t C2 C0 C0 (by omega) h_sjY hjt
      · have h_bj : t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s) <
            s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y := h_Base_jmin
        have h_st_pos : 0 < s * t := Nat.mul_pos (by omega) (by omega)
        have hinner := cert_inner_jmin dm M t Y s K W0 hWK h_bj
        have hm := Nat.mul_lt_mul_of_pos_left hinner h_st_pos
        have hl : C2 * (t * Y) * (t * Y) + s * s * C0 =
            s * t * (3 * dm * M * t * Y * Y + s * (K + 3 * dm * M * s)) := by dsimp only [C2, C0]; grind
        have hr_eq : s * C0 * (t * Y) = s * t * ((K + 3 * dm * M * s) * (t * Y)) := by dsimp only [C0]; grind
        omega
      · have htm1_pos : 1 ≤ t - 1 := by omega
        have hbase_t' : 3 * dm * M * s < (t - 1) * K := by
          have h1 : (t - 1) * W0 + 3 * s * dm * M < (t - 1) * (W0 + K) := by
            rw [hWK]
            have ha : (t - 1) * W0 = (t - 1) * w * v * (ℓ - 1 - dm) + 3 * (t - 1) * w * (v * dm + (M - t + 1 + d0) * d0) := by
              dsimp only [W0, U_gap, β]; grind
            have hb : (t - 1) * (3 * s * dm * dm) = 3 * (t - 1) * s * dm * dm := by grind
            rw [ha, hb]; exact h_Base_t
          rw [Nat.mul_add (t - 1) W0 K] at h1
          have hc : 3 * s * dm * M = 3 * dm * M * s := by grind
          rw [hc] at h1
          exact Nat.lt_of_add_lt_add_left h1
        exact cert_base_t_quad K t dm M s (by omega) hbase_t'
    let L_t := t * (C_j * U_gap + 3 * w * (j - 1) * (α * dm + β))
    let R_t := t * (3 * s' * dm * (j * dm - w))
    let Δst := t * st - s * (t - j)
    have hΔst : s * (t - j) + Δst = t * st := by dsimp only [Δst]; omega
    have hjdm_w : (j * dm - w) + M = (j - 1) * dm := by
      have hj1 : (j - 1) + 1 = j := by omega
      have hjm : j * dm = (j - 1) * dm + dm := by
        calc j * dm = ((j - 1) + 1) * dm := by rw [hj1]
          _ = (j - 1) * dm + dm := by rw [Nat.add_mul, Nat.one_mul]
      omega
    let remW := j * dm - w
    have hremW : remW + M = (j - 1) * dm := hjdm_w
    have hid_base : R_t + (C2 * j * j + C0) =
        L_t + C0 * j + Δst * (3 * j * dm * M + (j - 1) * w * U_gap) + s * (t - j) * (j - 1) * w * U_gap := by
      have hcb := cert_hid_base t (t - j) s' st s α v j (j - 1) dm M remW w U_gap β W0 K Δst
        h_s'_s h_alp_v (by omega) hw_dm hremW hWK hΔst (by omega) rfl
      have hL_eq : L_t = t * (w * (j - 1) * α * U_gap + 3 * w * (j - 1) * (α * dm + β)) := by
        dsimp only [L_t, C_j]
      rw [hL_eq]; exact hcb
    have hLt_Rt : L_t < R_t := by omega
    have hBase : C_j * U_gap + 3 * w * (j - 1) * (α * dm + β) < 3 * s' * dm * (j * dm - w) :=
      Nat.lt_of_mul_lt_mul_left hLt_Rt
    have hBj : C_j * U_gap < 3 * B_j := by
      dsimp only [B_j]
      have hc1 : 3 * (s' * dm * (j * dm - w)) = 3 * s' * dm * (j * dm - w) := by grind
      have hc2 : 3 * (w * (j - 1) * (α * dm + β)) = 3 * w * (j - 1) * (α * dm + β) := by grind
      rw [Nat.mul_sub_left_distrib 3 (s' * dm * (j * dm - w)) (w * (j - 1) * (α * dm + β)), hc1, hc2]
      omega
    exact ⟨hAmp, hBj⟩

private theorem mul16_lt_of_scaled (w Mt dm : Nat)
    (h : 4 * (4 * w) < (4 * Mt + 8) * (4 * dm)) :
    w < (Mt + 2) * dm := by
  have h1 : 16 * w = 4 * (4 * w) := by grind
  have h2 : 16 * ((Mt + 2) * dm) = (4 * Mt + 8) * (4 * dm) := by grind
  exact Nat.lt_of_mul_lt_mul_left (by omega : 16 * w < 16 * ((Mt + 2) * dm))

private theorem b_r1_M4 (k p M u zp : Nat)
    (hzp : p = 11 * k + zp) (hu : p + 1 + u = 3 * M) :
    3 * (4 * M) = 44 * k + 4 * zp + 4 * u + 4 := by
  omega

private theorem b_r1_vars (k p M t u dt e3 zp w dm Mt r1 : Nat)
    (h4k : 4 * k = 3 * (r1 + 1) + u + 6 * dt + 3 * e3 + zp + 4)
    (hM4 : 4 * M = 11 * r1 + 5 * u + 22 * dt + 11 * e3 + 5 * zp + 27)
    (ht4 : 4 * t = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14)
    (hzp : p = 11 * k + zp) (hw : w = p - M) (hdm : dm = p - 2 * M) (hMt : t + Mt = M) :
    4 * w = 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50 ∧
    4 * dm = 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23 ∧
    4 * Mt = 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13 := by
  omega

private theorem sub_two_eq_of_add (a b c d : Nat) (h : a + 2 * b + c = d) :
    a = d - 2 * b - c := by
  omega

private theorem a_v0_params (k p M r t dt e3 zp d0 dm : Nat)
    (ht : t + dt = 2 * k) (hℓ : r + M = 5 * k - 2 * dt - e3)
    (hr : r = d0 + 1) (hd0_pos : 1 ≤ d0) (hzp : p = 11 * k + zp) (hd0 : d0 = p - 3 * M)
    (h3M : 3 * M ≤ p) (hdm : dm = p - 2 * M) (hM_ge : 3 * k + 1 ≤ M) :
    4 * k = 2 * d0 + 6 * dt + 3 * e3 + zp + 3 ∧ 3 ≤ t ∧ dm = M + d0 ∧ d0 < M := by
  omega

private theorem a_v0_branch (t M w dm d0 : Nat)
    (ht3 : 3 ≤ t) (hM_d0 : d0 < M) (hdm_M : dm = M + d0) (hw_dm : w = dm + M) :
    w < t * dm ∧ w * (t - 1) * d0 + dm * w < t * dm * dm := by
  have hMpos : 0 < M := by omega
  have hw_jdm : w < t * dm := by
    have h1 : 3 * dm ≤ t * dm := Nat.mul_le_mul_right dm ht3
    omega
  have hB1 : w * (t - 1) * d0 + dm * w < t * dm * dm := by
    have htm2 : (t - 2) + 2 = t := by omega
    have htm1 : (t - 1) + 1 = t := by omega
    have hdM : d0 ≤ (t - 2) * M := by
      have := Nat.mul_le_mul_right M (by omega : 1 ≤ t - 2); omega
    have hw_M : w = 2 * M + d0 := by omega
    have hid : t * dm * dm = w * (t - 1) * d0 + dm * w + M * ((t - 2) * M - d0) := by
      let diff := (t - 2) * M - d0
      have hdiff : d0 + diff = (t - 2) * M := by dsimp only [diff]; omega
      rw [hdm_M, hw_M, ← htm2, ← htm1]
      grind
    have hM_le : M ≤ (t - 2) * M := by
      have h := Nat.mul_le_mul_right M (by omega : 1 ≤ t - 2)
      rwa [Nat.one_mul] at h
    have hdif_pos : 0 < (t - 2) * M - d0 := by omega
    have hmpos : 0 < M * ((t - 2) * M - d0) := Nat.mul_pos hMpos hdif_pos
    omega
  exact ⟨hw_jdm, hB1⟩

private theorem beta_factor_eq (s st t M r r' s' d0 : Nat)
    (h1 : s' + st = s) (h2 : r + M = t + s) (h3 : r' + st = r)
    (h4 : d0 + 1 < r') (h5 : t < M) :
    (s' - (r' - 1 - d0)) * d0 = (M - t + 1 + d0) * d0 := by
  congr 1; omega

private theorem case3_11k_w_lt
    (k p dt e3 t s ℓ M w dm d0 r : Nat)
    (hk : 1 ≤ k) (hp : 11 * k ≤ p)
    (ht : t + dt = 2 * k) (_ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hMℓ : M < ℓ)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hd0 : d0 = if 3 * M ≤ p then p - 3 * M else 0)
    (hr : r = ℓ - M) :
    w < (M - t + 2) * dm := by
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have hM_ge : 3 * k + 1 ≤ M := by omega
  have htM : t < M := by omega
  have hMℓ_pos : 1 ≤ r := by omega
  have hrs : r < s := by omega
  have h2M_lt_p : 2 * M < p := by omega
  have hdm_pos : 1 ≤ dm := by omega
  have hw_dm : w = dm + M := by omega
  let zp := p - 11 * k
  have hzp : p = 11 * k + zp := by omega
  let Mt := M - t
  have hMt : t + Mt = M := by dsimp only [Mt]; omega
  by_cases h3M : 3 * M ≤ p
  · have hd0_eq : d0 = p - 3 * M := by simp [hd0, h3M]
    clear hd0
    by_cases hv0 : r ≤ d0 + 1
    · by_cases hr1 : r = 1
      · have hd00 : d0 = 0 := by omega
        have h4k : 4 * k = 6 * dt + 3 * e3 + zp + 3 := by omega
        have hc := poly_r1_A0 dt e3 zp
        dsimp only at hc
        have h1 : 4 * w = 44 * dt + 22 * e3 + 10 * zp + 22 := by omega
        have h2 : 4 * dm = 22 * dt + 11 * e3 + 5 * zp + 11 := by omega
        have h3 : 4 * Mt = 14 * dt + 5 * e3 + 3 * zp + 5 := by dsimp only [Mt]; omega
        rw [← h1, ← h2, ← h3] at hc
        exact mul16_lt_of_scaled w Mt dm hc
      · have hMt2 : 4 ≤ Mt + 2 := by dsimp only [Mt]; omega
        have hmul : 4 * dm ≤ (Mt + 2) * dm := Nat.mul_le_mul_right dm hMt2
        dsimp only [Mt] at hmul
        omega
    · let v1 := r - d0 - 2
      have hv1 : r = d0 + (v1 + 1) + 1 := by omega
      have h4k : 4 * k = 2 * d0 + 3 * (v1 + 1) + 6 * dt + 3 * e3 + zp + 3 := by omega
      have hc := polyA_r1 d0 v1 dt e3 zp
      dsimp only at hc
      have h1 : 4 * w = 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44 := by omega
      have h2 : 4 * dm = 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22 := by omega
      have h3 : 4 * Mt = 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10 := by dsimp only [Mt]; omega
      rw [← h1, ← h2, ← h3] at hc
      exact mul16_lt_of_scaled w Mt dm hc
  · have hd0_eq : d0 = 0 := by simp [hd0, h3M]
    let u := 3 * M - p - 1
    have hu : p + 1 + u = 3 * M := by dsimp only [u]; omega
    clear hd0
    by_cases hr1 : r = 1
    · have h4k : 4 * k = u + 6 * dt + 3 * e3 + zp + 4 := by omega
      have h12M := b_r1_M4 k p M u zp hzp hu
      have hM4 : 4 * M = 5 * u + 22 * dt + 11 * e3 + 5 * zp + 16 := by omega
      have ht4 : 4 * t = 2 * u + 8 * dt + 6 * e3 + 2 * zp + 8 := by omega
      have hc := poly_r1_B0 u dt e3 zp
      dsimp only at hc
      have h1 : 4 * w = 6 * u + 44 * dt + 22 * e3 + 10 * zp + 28 := by omega
      have h2 : 4 * dm = 1 * u + 22 * dt + 11 * e3 + 5 * zp + 12 := by omega
      have h3 : 4 * Mt = 3 * u + 14 * dt + 5 * e3 + 3 * zp + 8 := by omega
      rw [← h1, ← h2, ← h3] at hc
      exact mul16_lt_of_scaled w Mt dm hc
    · let r1 := r - 2
      have hr1_eq : r = r1 + 2 := by dsimp only [r1]; omega
      have h4k : 4 * k = 3 * (r1 + 1) + u + 6 * dt + 3 * e3 + zp + 4 := by omega
      have h12M := b_r1_M4 k p M u zp hzp hu
      have hM4 : 4 * M = 11 * r1 + 5 * u + 22 * dt + 11 * e3 + 5 * zp + 27 := by omega
      have ht4 : 4 * t = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14 := by omega
      have hc := polyB_r1 r1 u dt e3 zp
      dsimp only at hc
      rcases b_r1_vars k p M t u dt e3 zp w dm Mt r1 h4k hM4 ht4 hzp hw hdm hMt with ⟨h1, h2, h3⟩
      rw [← h1, ← h2, ← h3] at hc
      exact mul16_lt_of_scaled w Mt dm hc

private theorem case3_11k_regimeA
    (k p dt e3 t s ℓ M w dm d0 r st j : Nat)
    (hk : 1 ≤ k) (hp : 11 * k ≤ p)
    (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hMℓ : M < ℓ)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hr : r = ℓ - M) (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t)
    (hd0_lt_r' : d0 < r - st) :
    let r' := r - st
    let s' := s - st
    let β := (M - t + 1 + d0) * d0
    let m_step := min (M - t) (j - 1)
    let U_gap := ℓ - 1 - dm
    (2 ≤ r' →
      w < j * dm ∧
      w * (j - 1) * (r' - 1) + dm * w < j * dm * dm) ∧
    (d0 + 2 ≤ r' →
      let α := r' - 1 - d0
      let A := s' * (2 * j * dm - w)
      let B_j := s' * dm * (j * dm - w) - w * (j - 1) * (α * dm + β)
      let C_j := w * (j - 1) * α
      9 * (j * C_j) ≤ 5 * m_step * A ∧
      C_j * U_gap < 3 * B_j) := by
  intro r' s' β m_step U_gap
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have hM_ge : 3 * k + 1 ≤ M := by omega
  have htM : t < M := by omega
  have hrs : r < s := by omega
  have h2M_lt_p : 2 * M < p := by omega
  have hw_dm : w = dm + M := by omega
  let zp := p - 11 * k
  have hzp : p = 11 * k + zp := by omega
  let Mt := M - t
  have hMt : t + Mt = M := by dsimp only [Mt]; omega
  have hd0r : d0 < r := by omega
  by_cases hv0 : r ≤ d0 + 1
  · have hr_eq : r = d0 + 1 := Nat.le_antisymm hv0 hd0r
    have hst0 : st = 0 := by
      clear h_tst hj2 hjt
      omega
    have hj_eq : j = t := by
      have : s * (t - j) = 0 := by rw [hst0, Nat.mul_zero] at h_tst; omega
      have : t - j = 0 := by rcases Nat.mul_eq_zero.mp this with h0 | h0; omega; exact h0
      exact Nat.le_antisymm hjt (Nat.le_of_sub_eq_zero this)
    refine ⟨fun hr'2 => ?_, fun hr'd0 => ?_⟩
    · have hd0_pos : 1 ≤ d0 := by
        have h2 : 2 ≤ r' := hr'2
        dsimp only [r'] at h2
        rw [hr_eq, hst0, Nat.sub_zero] at h2
        exact Nat.le_of_lt_succ h2
      have hℓ_sub : r + M = 5 * k - 2 * dt - e3 := by
        have hrM : r + M = ℓ := by rw [hr]; exact Nat.sub_add_cancel (Nat.le_of_lt hMℓ)
        rw [hrM]
        exact sub_two_eq_of_add ℓ dt e3 (5 * k) hℓ_5k
      rcases a_v0_params k p M r t dt e3 zp d0 dm ht hℓ_sub hr_eq hd0_pos hzp hd0_eq h3M hdm hM_ge with
        ⟨h4k, ht3, h2, hM_d0⟩
      have hr'1 : r' - 1 = d0 := by
        dsimp only [r']; rw [hr_eq, hst0]; simp
      rcases a_v0_branch t M w dm d0 ht3 hM_d0 h2 hw_dm with ⟨hw_jdm, hB1⟩
      rw [← hj_eq] at hw_jdm
      rw [← hj_eq, ← hr'1] at hB1
      exact ⟨hw_jdm, hB1⟩
    · dsimp only [r'] at hr'd0
      rw [hr_eq, hst0, Nat.sub_zero] at hr'd0
      exact absurd hr'd0 (Nat.not_le_of_lt (Nat.lt_succ_self (d0 + 1)))
  · let v := r - 1 - d0
    let v1 := v - 1
    have hv1_eq : v = v1 + 1 := by dsimp only [v, v1]; omega
    have hr_eq : r = d0 + (v1 + 1) + 1 := by dsimp only [v, v1]; omega
    have h4k : 4 * k = 2 * d0 + 3 * (v1 + 1) + 6 * dt + 3 * e3 + zp + 3 := by omega
    have ht4 : 4 * t = 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 12 := by omega
    have htm1_4 : 4 * (t - 1) = 4 * d0 + 6 * v1 + 8 * dt + 6 * e3 + 2 * zp + 8 := by omega
    have hs4 : 4 * s = 6 * d0 + 9 * v1 + 14 * dt + 5 * e3 + 3 * zp + 18 := by omega
    have hM4 : 4 * M = 6 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22 := by omega
    have hMt4 : 4 * Mt = 2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10 := by dsimp only [Mt]; omega
    have hw4 : 4 * w = 16 * d0 + 22 * v1 + 44 * dt + 22 * e3 + 10 * zp + 44 := by omega
    have hdm4 : 4 * dm = 10 * d0 + 11 * v1 + 22 * dt + 11 * e3 + 5 * zp + 22 := by omega
    have hrm1_4 : 4 * (r - 1) = 4 * d0 + 4 * v1 + 4 := by omega
    have hU4 : 4 * U_gap = 4 * v1 + 4 := by dsimp only [U_gap]; omega
    have hbeta4 : 4 * β = d0 * ((2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10) + 4 * d0 + 4) := by
      dsimp only [β]; rw [← hMt4]; grind
    have h_jdm : s * w < t * (Mt + 2) * dm := by
      have hc := polyA_jdm_gt_w d0 v1 dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hMt4, ← hw4, ← hdm4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind : 64 * (s * w) < 64 * (t * (Mt + 2) * dm))
    have h_B1_t : w * (t - 1) * (r - 1) + dm * w < t * dm * dm := by
      have hc := polyA_B1_t d0 v1 dt e3 zp; dsimp only at hc
      rw [← ht4, ← htm1_4, ← hrm1_4, ← hw4, ← hdm4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind : 64 * (w * (t - 1) * (r - 1) + dm * w) < 64 * (t * dm * dm))
    have h_B1_jmin : w * t * (Mt + 2) + s * dm * w < t * (Mt + 2) * dm * dm + w * s := by
      have hc := polyA_B1_jmin d0 v1 dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hMt4, ← hw4, ← hdm4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind : 256 * (w * t * (Mt + 2) + s * dm * w) < 256 * (t * (Mt + 2) * dm * dm + w * s))
    have h_Amp_asym : 9 * w * v ≤ 10 * s * dm := by
      have hc := polyA_Amp_j_asym d0 v1 dt e3 zp; dsimp only at hc
      rw [← hs4, ← hw4, ← hdm4, ← hv1_eq] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 16 * (9 * w * v) ≤ 16 * (10 * s * dm)) (by omega)
    have h_Amp_jmin : 9 * w * t * (Mt + 2) * v + 5 * s * s * w ≤ 10 * s * t * (Mt + 2) * dm := by
      have hc := polyA_Amp_j_jmin d0 v1 dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hMt4, ← hw4, ← hdm4, ← hv1_eq] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 256 * (9 * w * t * (Mt + 2) * v + 5 * s * s * w) ≤ 256 * (10 * s * t * (Mt + 2) * dm)) (by omega)
    have h_Amp_Mtt : 9 * w * t * (t - 1) * v + 5 * Mt * s * w ≤ 10 * Mt * s * t * dm := by
      have hc := polyA_Amp_Mt_t d0 v1 dt e3 zp; dsimp only at hc
      rw [← ht4, ← htm1_4, ← hs4, ← hMt4, ← hw4, ← hdm4, ← hv1_eq] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 256 * (9 * w * t * (t - 1) * v + 5 * Mt * s * w) ≤ 256 * (10 * Mt * s * t * dm)) (by omega)
    have h_Amp_Mtlo : 9 * w * (Mt + 2) * (Mt + 1) * v + 5 * Mt * s * w ≤ 10 * Mt * s * (Mt + 2) * dm := by
      have hc := polyA_Amp_Mt_lo d0 v1 dt e3 zp; dsimp only at hc
      rw [← hs4, ← hMt4, ← hw4, ← hdm4, ← hv1_eq] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 256 * (9 * w * (Mt + 2) * (Mt + 1) * v + 5 * Mt * s * w) ≤ 256 * (10 * Mt * s * (Mt + 2) * dm)) (by omega)
    have h_Base_t : (t - 1) * w * v * U_gap + 3 * (t - 1) * w * (v * dm + β) + 3 * s * dm * M < 3 * (t - 1) * s * dm * dm := by
      have hc := polyA_Base_t d0 v1 dt e3 zp; dsimp only at hc
      rw [← htm1_4, ← hs4, ← hM4, ← hw4, ← hdm4, ← hU4, ← hbeta4, ← hv1_eq] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind :
        256 * ((t - 1) * w * v * U_gap + 3 * (t - 1) * w * (v * dm + β) + 3 * s * dm * M) <
        256 * (3 * (t - 1) * s * dm * dm))
    have h_Base_jmin :
        let Y := Mt + 2 + d0
        let W0 := 3 * w * (v * dm + β) + w * v * U_gap
        t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s) <
          s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y := by
      intro Y W0
      have hc := polyA_Base_jmin d0 v1 dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hM4, ← hw4, ← hdm4, ← hU4, ← hbeta4, ← hv1_eq] at hc
      have hY4 : (2 * d0 + 5 * v1 + 14 * dt + 5 * e3 + 3 * zp + 10) + 8 + 4 * d0 = 4 * Y := by
        rw [← hMt4]; dsimp only [Y]; omega
      rw [hY4] at hc
      have hW4 : 12 * (4 * w) * (v * (4 * dm) + 4 * β) + 4 * (4 * w) * v * (4 * U_gap) = 64 * W0 := by
        dsimp only [W0]; grind
      rw [hW4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind :
        1024 * (t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s)) <
        1024 * (s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y))
    exact case3_11k_core_from_certs t s ℓ M w dm d0 r st j v ht2 htM (by omega)
      (by omega) (by omega) hrs hw_dm rfl (by omega) (by omega) hst h_tst hj2 hjt
      h_jdm h_B1_t h_B1_jmin h_Amp_asym h_Amp_jmin h_Amp_Mtt h_Amp_Mtlo h_Base_t h_Base_jmin

private theorem case3_11k_regimeB
    (k p dt e3 t s ℓ M w dm d0 r st j : Nat)
    (hk : 1 ≤ k) (hp : 11 * k ≤ p)
    (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (_h2M : p - ℓ < 2 * M) (hMℓ : M < ℓ)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (h3M : ¬(3 * M ≤ p)) (hd0_eq : d0 = 0)
    (hr : r = ℓ - M) (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t)
    (_hd0_lt_r' : d0 < r - st) :
    let r' := r - st
    let s' := s - st
    let β := (M - t + 1 + d0) * d0
    let m_step := min (M - t) (j - 1)
    let U_gap := ℓ - 1 - dm
    (2 ≤ r' →
      w < j * dm ∧
      w * (j - 1) * (r' - 1) + dm * w < j * dm * dm) ∧
    (d0 + 2 ≤ r' →
      let α := r' - 1 - d0
      let A := s' * (2 * j * dm - w)
      let B_j := s' * dm * (j * dm - w) - w * (j - 1) * (α * dm + β)
      let C_j := w * (j - 1) * α
      9 * (j * C_j) ≤ 5 * m_step * A ∧
      C_j * U_gap < 3 * B_j) := by
  intro r' s' β m_step U_gap
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have hM_ge : 3 * k + 1 ≤ M := by omega
  have htM : t < M := by omega
  have hrs : r < s := by omega
  have hw_dm : w = dm + M := by omega
  let zp := p - 11 * k
  have hzp : p = 11 * k + zp := by omega
  let Mt := M - t
  have hMt : t + Mt = M := by dsimp only [Mt]; omega
  by_cases hr2 : r ≤ 1
  · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · have hd0r : 2 ≤ r := by omega
    let r1 := r - 2
    let u := 3 * M - p - 1
    let v := r1 + 1
    have hv_eq : v = r - 1 - d0 := by dsimp only [v, r1]; omega
    have h4k : 4 * k = 3 * (r1 + 1) + u + 6 * dt + 3 * e3 + zp + 4 := by dsimp only [r1, u]; omega
    have ht4 : 4 * t = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 14 := by omega
    have htm1_4 : 4 * (t - 1) = 6 * r1 + 2 * u + 8 * dt + 6 * e3 + 2 * zp + 10 := by omega
    have hs4 : 4 * s = 9 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 21 := by omega
    have hM4 : 4 * M = 11 * r1 + 5 * u + 22 * dt + 11 * e3 + 5 * zp + 27 := by omega
    have hMt4 : 4 * Mt = 5 * r1 + 3 * u + 14 * dt + 5 * e3 + 3 * zp + 13 := by dsimp only [Mt]; omega
    have hw4 : 4 * w = 22 * r1 + 6 * u + 44 * dt + 22 * e3 + 10 * zp + 50 := by omega
    have hdm4 : 4 * dm = 11 * r1 + 1 * u + 22 * dt + 11 * e3 + 5 * zp + 23 := by omega
    have hrm1_4 : 4 * (r - 1) = 4 * r1 + 4 := by dsimp only [r1]; omega
    have hU4 : 4 * U_gap = 4 * r1 + 4 * u + 8 := by dsimp only [U_gap, r1, u]; omega
    have hbeta0 : β = 0 := by dsimp only [β]; rw [hd0_eq, Nat.mul_zero]
    have h_jdm : s * w < t * (Mt + 2) * dm := by
      have hc := polyB_jdm_gt_w r1 u dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hMt4, ← hw4, ← hdm4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind : 64 * (s * w) < 64 * (t * (Mt + 2) * dm))
    have h_B1_t : w * (t - 1) * (r - 1) + dm * w < t * dm * dm := by
      have hc := polyB_B1_t r1 u dt e3 zp; dsimp only at hc
      rw [← ht4, ← htm1_4, ← hrm1_4, ← hw4, ← hdm4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind : 64 * (w * (t - 1) * (r - 1) + dm * w) < 64 * (t * dm * dm))
    have h_B1_jmin : w * t * (Mt + 2) + s * dm * w < t * (Mt + 2) * dm * dm + w * s := by
      have hc := polyB_B1_jmin r1 u dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hMt4, ← hw4, ← hdm4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind : 256 * (w * t * (Mt + 2) + s * dm * w) < 256 * (t * (Mt + 2) * dm * dm + w * s))
    have h_Amp_asym : 9 * w * v ≤ 10 * s * dm := by
      have hc := polyB_Amp_j_asym r1 u dt e3 zp; dsimp only at hc
      rw [← hs4, ← hw4, ← hdm4] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 16 * (9 * w * v) ≤ 16 * (10 * s * dm)) (by omega)
    have h_Amp_jmin : 9 * w * t * (Mt + 2) * v + 5 * s * s * w ≤ 10 * s * t * (Mt + 2) * dm := by
      have hc := polyB_Amp_j_jmin r1 u dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hMt4, ← hw4, ← hdm4] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 256 * (9 * w * t * (Mt + 2) * v + 5 * s * s * w) ≤ 256 * (10 * s * t * (Mt + 2) * dm)) (by omega)
    have h_Amp_Mtt : 9 * w * t * (t - 1) * v + 5 * Mt * s * w ≤ 10 * Mt * s * t * dm := by
      have hc := polyB_Amp_Mt_t r1 u dt e3 zp; dsimp only at hc
      rw [← ht4, ← htm1_4, ← hs4, ← hMt4, ← hw4, ← hdm4] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 256 * (9 * w * t * (t - 1) * v + 5 * Mt * s * w) ≤ 256 * (10 * Mt * s * t * dm)) (by omega)
    have h_Amp_Mtlo : 9 * w * (Mt + 2) * (Mt + 1) * v + 5 * Mt * s * w ≤ 10 * Mt * s * (Mt + 2) * dm := by
      have hc := polyB_Amp_Mt_lo r1 u dt e3 zp; dsimp only at hc
      rw [← hs4, ← hMt4, ← hw4, ← hdm4] at hc
      exact Nat.le_of_mul_le_mul_left (by grind : 256 * (9 * w * (Mt + 2) * (Mt + 1) * v + 5 * Mt * s * w) ≤ 256 * (10 * Mt * s * (Mt + 2) * dm)) (by omega)
    have h_Base_t : (t - 1) * w * v * U_gap + 3 * (t - 1) * w * (v * dm + β) + 3 * s * dm * M < 3 * (t - 1) * s * dm * dm := by
      have hc := polyB_Base_t r1 u dt e3 zp; dsimp only at hc
      rw [← htm1_4, ← hs4, ← hM4, ← hw4, ← hdm4, ← hU4] at hc
      rw [hbeta0, Nat.add_zero]
      exact Nat.lt_of_mul_lt_mul_left (by grind :
        256 * ((t - 1) * w * v * U_gap + 3 * (t - 1) * w * (v * dm) + 3 * s * dm * M) <
        256 * (3 * (t - 1) * s * dm * dm))
    have h_Base_jmin :
        let Y := Mt + 2 + d0
        let W0 := 3 * w * (v * dm + β) + w * v * U_gap
        t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s) <
          s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y := by
      intro Y W0
      have hc := polyB_Base_jmin r1 u dt e3 zp; dsimp only at hc
      rw [← ht4, ← hs4, ← hM4, ← hMt4, ← hw4, ← hdm4, ← hU4] at hc
      have hY4 : 4 * Mt + 8 = 4 * Y := by dsimp only [Y]; omega
      have hv4 : r1 + 1 = v := rfl
      rw [hv4] at hc
      have hW0_eq : W0 = 3 * w * (v * dm) + w * v * U_gap := by dsimp only [W0]; rw [hbeta0, Nat.add_zero]
      have hW4 : 12 * (4 * w) * v * (4 * dm) + 4 * (4 * w) * v * (4 * U_gap) = 64 * W0 := by
        rw [hW0_eq]; grind
      rw [hY4, hW4] at hc
      exact Nat.lt_of_mul_lt_mul_left (by grind :
        1024 * (t * Y * W0 + 3 * s * s * dm * dm + 3 * dm * M * (t * Y * Y + s * s)) <
        1024 * (s * W0 + 3 * t * Y * s * dm * dm + 3 * dm * M * s * t * Y))
    exact case3_11k_core_from_certs t s ℓ M w dm d0 r st j v ht2 htM (by omega)
      (by omega) (by omega) hrs hw_dm hv_eq (by omega) (by omega) hst h_tst hj2 hjt
      h_jdm h_B1_t h_B1_jmin h_Amp_asym h_Amp_jmin h_Amp_Mtt h_Amp_Mtlo h_Base_t
      (by dsimp only [Mt, U_gap, β] at h_Base_jmin; simpa only [hd0_eq] using h_Base_jmin)

theorem case3_11k_bounds
    (k p dt e3 t s ℓ M w dm d0 r st j : Nat)
    (hk : 1 ≤ k) (hp : 11 * k ≤ p)
    (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hMℓ : M < ℓ)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hd0 : d0 = if 3 * M ≤ p then p - 3 * M else 0)
    (hr : r = ℓ - M) (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) :
    let r' := r - st
    let s' := s - st
    let β := (M - t + 1 + d0) * d0
    let m_step := min (M - t) (j - 1)
    let U_gap := ℓ - 1 - dm
    t < M ∧ r < s ∧ dm + 1 ≤ ℓ ∧ 1 ≤ m_step ∧
    w < (M - t + 2) * dm ∧
    (d0 < r' →
      (2 ≤ r' →
        w < j * dm ∧
        w * (j - 1) * (r' - 1) + dm * w < j * dm * dm) ∧
      (d0 + 2 ≤ r' →
        let α := r' - 1 - d0
        let A := s' * (2 * j * dm - w)
        let B_j := s' * dm * (j * dm - w) - w * (j - 1) * (α * dm + β)
        let C_j := w * (j - 1) * α
        9 * (j * C_j) ≤ 5 * m_step * A ∧
        C_j * U_gap < 3 * B_j)) := by
  intro r' s' β m_step U_gap
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have hM_ge : 3 * k + 1 ≤ M := by omega
  have htM : t < M := by omega
  have hMℓ_pos : 1 ≤ r := by omega
  have hrs : r < s := by omega
  have hdm_ℓ : dm + 1 ≤ ℓ := by omega
  have hm_pos : 1 ≤ m_step := by dsimp only [m_step]; omega
  refine ⟨htM, hrs, hdm_ℓ, hm_pos, ?_, ?_⟩
  · exact case3_11k_w_lt k p dt e3 t s ℓ M w dm d0 r hk hp ht ht2 hs hℓ h2M hMℓ hw hdm hd0 hr
  · intro hd0_lt_r'
    by_cases h3M : 3 * M ≤ p
    · have hd0_eq : d0 = p - 3 * M := by simp [hd0, h3M]
      exact case3_11k_regimeA k p dt e3 t s ℓ M w dm d0 r st j hk hp ht ht2 hs hℓ h2M hMℓ hw hdm h3M hd0_eq hr hst h_tst hj2 hjt hd0_lt_r'
    · have hd0_eq : d0 = 0 := by simp [hd0, h3M]
      exact case3_11k_regimeB k p dt e3 t s ℓ M w dm d0 r st j hk hp ht ht2 hs hℓ h2M hMℓ hw hdm h3M hd0_eq hr hst h_tst hj2 hjt hd0_lt_r'

/-! ## Section 6: Minimal Core Embedding Theorem (`11k ≤ p`) -/

def listAt {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listAt d xs k

theorem listAt_mem {α : Type} (d : α) (L : List α) :
    ∀ k, k < L.length → listAt d L k ∈ L := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons x xs ih =>
    intro k hk
    cases k with
    | zero => exact List.mem_cons_self
    | succ k' =>
      simp only [listAt, List.length_cons] at hk ⊢
      exact List.mem_cons_of_mem _ (ih k' (by omega))

theorem listAt_inj {α : Type} (d : α) (L : List α) (hnd : L.Nodup) :
    ∀ i j, i < L.length → j < L.length → listAt d L i = listAt d L j → i = j := by
  induction L with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
    intro i j hi hj heq
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [listAt] at heq
        simp only [List.length_cons] at hj
        exact absurd (heq ▸ listAt_mem d xs j' (by omega)) hnd'.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [listAt] at heq
        simp only [List.length_cons] at hi
        exact absurd (heq.symm ▸ listAt_mem d xs i' (by omega)) hnd'.1
      | succ j' =>
        simp only [listAt, List.length_cons] at heq hi hj
        exact congrArg Nat.succ (ih hnd'.2 i' j' (by omega) (by omega) heq)

theorem mem_iff_exists_listAt {α : Type} (d : α) (L : List α) (x : α) :
    x ∈ L ↔ ∃ i : Fin L.length, listAt d L i.val = x := by
  induction L with
  | nil =>
    constructor
    · intro hx; cases hx
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | cons y ys ih =>
    constructor
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hys
      · exact ⟨⟨0, by simp⟩, rfl⟩
      · rcases (ih.mp hys) with ⟨⟨i, hi⟩, heq⟩
        exact ⟨⟨i + 1, by simp [hi]⟩, heq⟩
    · rintro ⟨⟨i, hi⟩, heq⟩
      cases i with
      | zero => simp only [listAt] at heq; subst heq; exact List.mem_cons_self
      | succ i' =>
        simp only [listAt, List.length_cons] at heq hi
        exact List.mem_cons_of_mem _ (ih.mpr ⟨⟨i', by omega⟩, heq⟩)

theorem sum_map_finRange_listAt {α : Type} [DecidableEq α] (d : α) (L : List α)
    (hnd : L.Nodup) (f : α → Nat) :
    ((List.finRange L.length).map fun i : Fin L.length => f (listAt d L i.val)).sum =
    (L.map f).sum := by
  let L' := (List.finRange L.length).map fun i : Fin L.length => listAt d L i.val
  have hL'_nd : L'.Nodup := by
    have : ∀ K : List (Fin L.length), K.Nodup →
        (K.map fun i : Fin L.length => listAt d L i.val).Nodup := by
      intro K hK
      induction K with
      | nil => simp
      | cons a as ih =>
        have hndK := List.nodup_cons.mp hK
        refine List.nodup_cons.mpr ⟨?_, ih hndK.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq : b = a := Fin.ext (listAt_inj d L hnd b.val a.val b.isLt a.isLt hba)
        exact hndK.1 (heq ▸ hb)
    exact this _ (List.nodup_finRange L.length)
  have h1 : (L'.map f).sum ≤ (L.map f).sum :=
    nodup_sublist_sum_le f L' L hL'_nd (fun x hx => by
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact listAt_mem d L i.val i.isLt)
  have h2 : (L.map f).sum ≤ (L'.map f).sum :=
    nodup_sublist_sum_le f L L' hnd (fun x hx => by
      rcases (mem_iff_exists_listAt d L x).mp hx with ⟨i, hi⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩)
  have hcomp : (L'.map f) = ((List.finRange L.length).map fun i : Fin L.length => f (listAt d L i.val)) := by
    simp [L', List.map_map, Function.comp]
  rw [← hcomp]
  omega

theorem filter_eq_of_eq_on {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons, hx, hxs]

def coreS2 {ℓ : Nat} (H : SimpleGraph ℓ) : List (Fin ℓ) :=
  (List.finRange ℓ).filter fun v => decide (H.deg v = 2)

def coreV3 {ℓ : Nat} (H : SimpleGraph ℓ) : List (Fin ℓ) :=
  (List.finRange ℓ).filter fun v => decide (3 ≤ H.deg v)

def coreDelta {ℓ : Nat} (H : SimpleGraph ℓ) : Nat :=
  ((coreV3 H).map fun v => H.deg v - 3).sum

def coreE3 {ℓ : Nat} (H : SimpleGraph ℓ) : Nat :=
  ((coreV3 H).map fun u => ((coreV3 H).filter fun v => decide (u.val < v.val) && H.adj u v).length).sum

def s2NbrList {ℓ : Nat} (H : SimpleGraph ℓ) (u : Fin ℓ) : List (Fin ℓ) :=
  (List.finRange ℓ).filter fun v => H.adj u v

def s2Nbr1 {ℓ : Nat} (H : SimpleGraph ℓ) (hℓ : 0 < ℓ) (u : Fin ℓ) : Fin ℓ :=
  listAt ⟨0, hℓ⟩ (s2NbrList H u) 0

def s2Nbr2 {ℓ : Nat} (H : SimpleGraph ℓ) (hℓ : 0 < ℓ) (u : Fin ℓ) : Fin ℓ :=
  listAt ⟨0, hℓ⟩ (s2NbrList H u) 1

theorem s2Nbr_props {ℓ k : Nat} (H : SimpleGraph ℓ) (hmc : H.IsMinCore k)
    (hℓ : 0 < ℓ) (u : Fin ℓ) (hu : u ∈ coreS2 H) :
    let a := s2Nbr1 H hℓ u
    let b := s2Nbr2 H hℓ u
    H.adj u a = true ∧ H.adj u b = true ∧ a ≠ b ∧
    a ∈ coreV3 H ∧ b ∈ coreV3 H ∧
    ∀ v : Fin ℓ, H.adj u v = true → v = a ∨ v = b := by
  intro a b
  have hdu : H.deg u = 2 := by
    simp only [coreS2, List.mem_filter, decide_eq_true_eq] at hu
    exact hu.2
  have hnd : (s2NbrList H u).Nodup := (List.nodup_finRange ℓ).filter _
  have hlen : (s2NbrList H u).length = 2 := hdu
  have ha_mem : a ∈ s2NbrList H u := by
    dsimp only [a, s2Nbr1]
    exact listAt_mem (⟨0, hℓ⟩ : Fin ℓ) _ 0 (by omega)
  have hb_mem : b ∈ s2NbrList H u := by
    dsimp only [b, s2Nbr2]
    exact listAt_mem (⟨0, hℓ⟩ : Fin ℓ) _ 1 (by omega)
  have ha_adj : H.adj u a = true := (List.mem_filter.mp ha_mem).2
  have hb_adj : H.adj u b = true := (List.mem_filter.mp hb_mem).2
  have hne : a ≠ b := fun heq => by
    have := listAt_inj (⟨0, hℓ⟩ : Fin ℓ) _ hnd 0 1 (by omega) (by omega) heq
    omega
  have ha_V3 : a ∈ coreV3 H := by
    have hge := hmc.2.2.2.1 a
    have hne2 : H.deg a ≠ 2 := fun h2 => hmc.2.2.2.2 u a ha_adj hdu h2
    exact List.mem_filter.mpr ⟨List.mem_finRange a, by simp only [decide_eq_true_eq]; omega⟩
  have hb_V3 : b ∈ coreV3 H := by
    have hge := hmc.2.2.2.1 b
    have hne2 : H.deg b ≠ 2 := fun h2 => hmc.2.2.2.2 u b hb_adj hdu h2
    exact List.mem_filter.mpr ⟨List.mem_finRange b, by simp only [decide_eq_true_eq]; omega⟩
  refine ⟨ha_adj, hb_adj, hne, ha_V3, hb_V3, fun v hv => ?_⟩
  by_cases h1 : v = a
  · exact Or.inl h1
  · by_cases h2 : v = b
    · exact Or.inr h2
    · exfalso
      have hv_mem : v ∈ s2NbrList H u := List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
      have hnd3 : ([a, b, v] : List (Fin ℓ)).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
        · intro hm
          rcases List.mem_cons.mp hm with heq | hm'
          · exact hne heq
          · simp only [List.mem_singleton] at hm'; exact h1 hm'.symm
        · intro hm; simp only [List.mem_singleton] at hm; exact h2 hm.symm
      have hsub := length_le_of_nodup_subset [a, b, v] (s2NbrList H u) hnd3
        (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      simp only [List.length_cons, List.length_nil] at hsub
      omega

theorem core_two_mul_e3 {ℓ : Nat} (H : SimpleGraph ℓ) :
    2 * coreE3 H = ((coreV3 H).map fun u => ((coreV3 H).filter fun v => H.adj u v).length).sum := by
  let V := coreV3 H
  have hpoint : ∀ u v : Fin ℓ,
      (if decide (u.val < v.val) && H.adj u v then 1 else 0) +
      (if decide (v.val < u.val) && H.adj v u then 1 else 0) =
      if H.adj u v then 1 else 0 := by
    intro u v
    by_cases huv : u.val < v.val
    · have hvu : ¬(v.val < u.val) := by omega
      cases hadj : H.adj u v <;> simp [huv, hvu]
    · by_cases hvu : v.val < u.val
      · have hadj' : H.adj v u = H.adj u v := H.symm v u
        cases hadj : H.adj u v <;> simp [huv, hvu, hadj, hadj']
      · have heq : u = v := Fin.ext (by omega)
        subst heq
        simp [H.loopless]
  have h1 : coreE3 H =
      (V.map fun u => (V.map fun v => if decide (u.val < v.val) && H.adj u v then 1 else 0).sum).sum := by
    unfold coreE3
    congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_ite _ _
  have h2 : coreE3 H =
      (V.map fun u => (V.map fun v => if decide (v.val < u.val) && H.adj v u then 1 else 0).sum).sum := by
    rw [h1]; exact sum_sum_swap V V _
  have h3 : (V.map fun u => (V.filter fun v => H.adj u v).length).sum =
      (V.map fun u => (V.map fun v => if H.adj u v then 1 else 0).sum).sum := by
    congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_ite _ _
  rw [h3]
  have hadd : coreE3 H + coreE3 H =
      (V.map fun u => (V.map fun v =>
        (if decide (u.val < v.val) && H.adj u v then 1 else 0) +
        (if decide (v.val < u.val) && H.adj v u then 1 else 0)).sum).sum := by
    calc coreE3 H + coreE3 H
        = (V.map fun u => (V.map fun v => if decide (u.val < v.val) && H.adj u v then 1 else 0).sum).sum +
          coreE3 H := congrArg (· + coreE3 H) h1
      _ = (V.map fun u => (V.map fun v => if decide (u.val < v.val) && H.adj u v then 1 else 0).sum).sum +
          (V.map fun u => (V.map fun v => if decide (v.val < u.val) && H.adj v u then 1 else 0).sum).sum :=
          congrArg _ h2
      _ = _ := by
        rw [← sum_map_add]
        congr 1; apply List.map_congr_left; intro u _; rw [← sum_map_add]
  have hswap : (V.map fun u => (V.map fun v =>
      (if decide (u.val < v.val) && H.adj u v then 1 else 0) +
      (if decide (v.val < u.val) && H.adj v u then 1 else 0)).sum).sum =
      (V.map fun u => (V.map fun v => if H.adj u v then 1 else 0).sum).sum := by
    congr 1; apply List.map_congr_left; intro u _; congr 1; apply List.map_congr_left; intro v _; exact hpoint u v
  omega

theorem core_params {ℓ k : Nat} (H : SimpleGraph ℓ) (hmc : H.IsMinCore k) :
    let S₂ := coreS2 H
    let V₃ := coreV3 H
    let s := S₂.length
    let t := V₃.length
    let Δ_t := coreDelta H
    let e₃ := coreE3 H
    S₂.Nodup ∧ V₃.Nodup ∧
    t + s = ℓ ∧ 2 ≤ t ∧
    t + Δ_t = 2 * k ∧
    H.edgeCount = e₃ + 2 * s ∧
    s + Δ_t + e₃ = 3 * k ∧
    ℓ + 2 * Δ_t + e₃ = 5 * k := by
  intro S₂ V₃ s t Δ_t e₃
  have hS₂_nd : S₂.Nodup := (List.nodup_finRange ℓ).filter _
  have hV₃_nd : V₃.Nodup := (List.nodup_finRange ℓ).filter _
  have hV3_eq : ((List.finRange ℓ).filter fun v => !(decide (H.deg v = 2))) = V₃ := by
    apply filter_eq_of_eq_on
    intro v _
    have := hmc.2.2.2.1 v
    by_cases h2 : H.deg v = 2 <;> simp [h2] <;> omega
  have hts : t + s = ℓ := by
    have hpart := filter_add_filter_not (List.finRange ℓ) (fun v => decide (H.deg v = 2))
    rw [hV3_eq] at hpart
    change s + t = (List.finRange ℓ).length at hpart
    rw [List.length_finRange] at hpart
    omega
  have ht2 : 2 ≤ t := by
    apply Classical.byContradiction
    intro hno
    have ht_le1 : t ≤ 1 := by omega
    have hs_pos : 1 ≤ s := by have := hmc.1; omega
    have hS₂_ne : S₂ ≠ [] := by
      intro h
      have : s = 0 := by simp [s, h]
      omega
    rcases List.exists_mem_of_ne_nil S₂ hS₂_ne with ⟨u, hu⟩
    have hnbr := s2Nbr_props H hmc (by have := hmc.1; omega) u hu
    have hsub := length_le_of_nodup_subset [s2Nbr1 H (by have := hmc.1; omega) u,
        s2Nbr2 H (by have := hmc.1; omega) u] V₃
      (List.nodup_cons.mpr ⟨by simp [hnbr.2.2.1], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)
      (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hnbr.2.2.2.1; exact hnbr.2.2.2.2.1)
    simp only [List.length_cons, List.length_nil] at hsub
    omega
  have hsum_deg : ((List.finRange ℓ).map H.deg).sum = (S₂.map H.deg).sum + (V₃.map H.deg).sum := by
    have hpart := filter_sum_partition (List.finRange ℓ) (fun v => decide (H.deg v = 2)) H.deg
    rw [hV3_eq] at hpart
    exact hpart.symm
  have hS₂_sum : (S₂.map H.deg).sum = 2 * s := by
    have : (S₂.map H.deg) = S₂.map fun _ => 2 := by
      apply List.map_congr_left
      intro v hv
      simp only [S₂, coreS2, List.mem_filter, decide_eq_true_eq] at hv
      exact hv.2
    rw [this, sum_map_const]
    omega
  have hV₃_sum : (V₃.map H.deg).sum = 3 * t + Δ_t := by
    have h1 : (V₃.map H.deg) = V₃.map fun v => 3 + (H.deg v - 3) := by
      apply List.map_congr_left
      intro v hv
      simp only [V₃, coreV3, List.mem_filter, decide_eq_true_eq] at hv
      omega
    rw [h1, sum_map_add, sum_map_const]
    change t * 3 + Δ_t = 3 * t + Δ_t
    omega
  have h2e : 2 * H.edgeCount = ((List.finRange ℓ).map H.deg).sum := two_mul_edgeCount_eq_sum_deg H
  have hk_eq : H.edgeCount = ℓ + k := hmc.2.2.1
  have ht_dt : t + Δ_t = 2 * k := by omega
  have hdeg_split : ∀ u : Fin ℓ,
      H.deg u = (V₃.filter fun v => H.adj u v).length + (S₂.filter fun v => H.adj u v).length := by
    intro u
    have hpart := filter_add_filter_not ((List.finRange ℓ).filter fun v => H.adj u v) (fun v => decide (H.deg v = 2))
    have h1 : (((List.finRange ℓ).filter fun v => H.adj u v).filter fun v => decide (H.deg v = 2)).length =
        (S₂.filter fun v => H.adj u v).length := by
      have ha : (((List.finRange ℓ).filter fun v => H.adj u v).filter fun v => decide (H.deg v = 2)).length ≤
          (S₂.filter fun v => H.adj u v).length :=
        length_le_of_nodup_subset _ _ (((List.nodup_finRange _).filter _).filter _) (fun v hv => by
          simp only [List.mem_filter, S₂, coreS2] at hv ⊢
          exact ⟨⟨hv.1.1, hv.2⟩, hv.1.2⟩)
      have hb : (S₂.filter fun v => H.adj u v).length ≤
          (((List.finRange ℓ).filter fun v => H.adj u v).filter fun v => decide (H.deg v = 2)).length :=
        length_le_of_nodup_subset _ _ (hS₂_nd.filter _) (fun v hv => by
          simp only [List.mem_filter, S₂, coreS2] at hv ⊢
          exact ⟨⟨hv.1.1, hv.2⟩, hv.1.2⟩)
      omega
    have h2 : (((List.finRange ℓ).filter fun v => H.adj u v).filter fun v => !(decide (H.deg v = 2))).length =
        (V₃.filter fun v => H.adj u v).length := by
      have ha : (((List.finRange ℓ).filter fun v => H.adj u v).filter fun v => !(decide (H.deg v = 2))).length ≤
          (V₃.filter fun v => H.adj u v).length :=
        length_le_of_nodup_subset _ _ (((List.nodup_finRange _).filter _).filter _) (fun v hv => by
          simp only [List.mem_filter, V₃, coreV3, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv ⊢
          have := hmc.2.2.2.1 v
          exact ⟨⟨hv.1.1, by omega⟩, hv.1.2⟩)
      have hb : (V₃.filter fun v => H.adj u v).length ≤
          (((List.finRange ℓ).filter fun v => H.adj u v).filter fun v => !(decide (H.deg v = 2))).length :=
        length_le_of_nodup_subset _ _ (hV₃_nd.filter _) (fun v hv => by
          simp only [List.mem_filter, V₃, coreV3, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv ⊢
          exact ⟨⟨hv.1.1, hv.2⟩, by omega⟩)
      omega
    have hfin : ((List.finRange ℓ).filter fun v => H.adj u v).length = H.deg u := rfl
    omega
  have hcross : (V₃.map fun u => (S₂.filter fun v => H.adj u v).length).sum = 2 * s := by
    calc (V₃.map fun u => (S₂.filter fun v => H.adj u v).length).sum
        = (V₃.map fun u => (S₂.map fun v => if H.adj u v then 1 else 0).sum).sum := by
          congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_ite _ _
      _ = (S₂.map fun v => (V₃.map fun u => if H.adj u v then 1 else 0).sum).sum :=
          sum_sum_swap V₃ S₂ _
      _ = (S₂.map fun v => (V₃.map fun u => if H.adj v u then 1 else 0).sum).sum := by
          congr 1; apply List.map_congr_left; intro v _; congr 1
          apply List.map_congr_left; intro u _; rw [H.symm]
      _ = (S₂.map fun v => (V₃.filter fun u => H.adj v u).length).sum := by
          congr 1; apply List.map_congr_left; intro v _
          exact (filter_length_eq_sum_ite V₃ (fun u => H.adj v u)).symm
      _ = (S₂.map fun _ => 2).sum := by
          congr 1; apply List.map_congr_left; intro v hv
          have hv_deg : H.deg v = 2 := by
            simp only [S₂, coreS2, List.mem_filter, decide_eq_true_eq] at hv; exact hv.2
          have hsp := hdeg_split v
          have hzero : (S₂.filter fun w => H.adj v w).length = 0 := by
            by_cases hne : S₂.filter (fun w => H.adj v w) = []
            · simp [hne]
            · exfalso
              rcases List.exists_mem_of_ne_nil _ hne with ⟨w, hw⟩
              have hw' := List.mem_filter.mp hw
              have hw_deg : H.deg w = 2 := by
                simp only [S₂, coreS2, List.mem_filter, decide_eq_true_eq] at hw'; exact hw'.1.2
              exact hmc.2.2.2.2 v w hw'.2 hv_deg hw_deg
          omega
      _ = 2 * s := by rw [sum_map_const]; omega
  have hV3_tot : (V₃.map H.deg).sum = 2 * e₃ + 2 * s := by
    have h1 : (V₃.map H.deg).sum =
        (V₃.map fun u => (V₃.filter fun v => H.adj u v).length).sum +
        (V₃.map fun u => (S₂.filter fun v => H.adj u v).length).sum := by
      rw [← sum_map_add]
      congr 1; apply List.map_congr_left; intro u _; exact hdeg_split u
    rw [h1, core_two_mul_e3 H, hcross]
  refine ⟨hS₂_nd, hV₃_nd, hts, ht2, ht_dt, ?_, ?_, ?_⟩ <;> omega

theorem embed_core_case2 {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (htf : R.IsTriangleFree) (hp : 8 * k ≤ p)
    (I : List (Fin p)) (_hI : R.IsIndep I) (hImax : ∀ S, R.IsIndep S → S.length ≤ I.length)
    (h2M : 2 * I.length ≤ p - ℓ) :
    H.EmbedsInCompl R := by
  have hp_pos : 0 < p := by have := hmc.2.1; omega
  have hℓ_pos : 0 < ℓ := by have := hmc.1; omega
  letI : Inhabited (Fin p) := ⟨⟨0, hp_pos⟩⟩
  let dℓ : Fin ℓ := ⟨0, hℓ_pos⟩
  let S₂ := coreS2 H
  let V₃ := coreV3 H
  let s := S₂.length
  let t := V₃.length
  let Δ_t := coreDelta H
  let e₃ := coreE3 H
  rcases core_params H hmc with ⟨hS₂_nd, hV₃_nd, hts, ht2, ht_dt, he_eq, hs_dt_e3, h5k⟩
  have hts' : V₃.length + S₂.length = ℓ := hts
  have ht_dt' : V₃.length + coreDelta H = 2 * k := ht_dt
  have h_le_8k : V₃.length + 2 * coreE3 H ≤ 8 * k := by omega
  have h8k_p : 8 * k ≤ p := by omega
  let F : SimpleGraph t :=
    { adj := fun i j => H.adj (listAt dℓ V₃ i.val) (listAt dℓ V₃ j.val)
      symm := fun i j => H.symm _ _
      loopless := fun i => H.loopless _ }
  have hF_e : F.edgeCount = e₃ := by
    have h1 := two_mul_edgeCount_eq_sum_deg F
    have h2 := core_two_mul_e3 H
    have hdeg_eq : ∀ i : Fin t, F.deg i = (V₃.filter fun v => H.adj (listAt dℓ V₃ i.val) v).length := by
      intro i
      unfold SimpleGraph.deg
      rw [filter_length_eq_sum_ite, filter_length_eq_sum_ite]
      exact sum_map_finRange_listAt dℓ V₃ hV₃_nd (fun v => if H.adj (listAt dℓ V₃ i.val) v then 1 else 0)
    have hsum_eq : ((List.finRange t).map F.deg).sum =
        (V₃.map fun u => (V₃.filter fun v => H.adj u v).length).sum := by
      calc ((List.finRange t).map F.deg).sum
          = ((List.finRange t).map fun i => (V₃.filter fun v => H.adj (listAt dℓ V₃ i.val) v).length).sum := by
            congr 1; apply List.map_congr_left; intro i _; exact hdeg_eq i
        _ = (V₃.map fun u => (V₃.filter fun v => H.adj u v).length).sum := by
            exact sum_map_finRange_listAt dℓ V₃ hV₃_nd
              (fun u => (V₃.filter fun v => H.adj u v).length)
    have h2' : 2 * coreE3 H = (V₃.map fun u => (V₃.filter fun v => H.adj u v).length).sum := h2
    change F.edgeCount = coreE3 H
    omega
  have hF_bound : t + 2 * F.edgeCount ≤ p := by
    change V₃.length + 2 * F.edgeCount ≤ p
    omega
  rcases ramsey_K3_le_v_add_two_e F R htf hF_bound with ⟨φV3, hφV3_inj, hφV3_maps⟩
  let dP : Fin p := ⟨0, hp_pos⟩
  let P₀ : List (Fin ℓ × Fin p) := (List.finRange t).map fun i => (listAt dℓ V₃ i.val, φV3 i)
  have hP₀_len : P₀.length = t := by simp [P₀, List.length_finRange]
  have hP₀_1 : (P₀.map Prod.fst).Nodup := by
    have hmap : P₀.map Prod.fst = (List.finRange t).map fun i : Fin t => listAt dℓ V₃ i.val := by
      simp [P₀, List.map_map, Function.comp]
    rw [hmap]
    have : ∀ K : List (Fin t), K.Nodup → (K.map fun i : Fin t => listAt dℓ V₃ i.val).Nodup := by
      intro K hK
      induction K with
      | nil => simp
      | cons a as ih =>
        have hk := List.nodup_cons.mp hK
        refine List.nodup_cons.mpr ⟨?_, ih hk.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact hk.1 ((Fin.ext (listAt_inj dℓ V₃ hV₃_nd b.val a.val b.isLt a.isLt hba)) ▸ hb)
    exact this _ (List.nodup_finRange t)
  have hP₀_2 : (P₀.map Prod.snd).Nodup := by
    have hmap : P₀.map Prod.snd = (List.finRange t).map φV3 := by
      simp [P₀, List.map_map, Function.comp]
    rw [hmap]
    have : ∀ K : List (Fin t), K.Nodup → (K.map φV3).Nodup := by
      intro K hK
      induction K with
      | nil => simp
      | cons a as ih =>
        have hk := List.nodup_cons.mp hK
        refine List.nodup_cons.mpr ⟨?_, ih hk.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact hk.1 ((hφV3_inj hba) ▸ hb)
    exact this _ (List.nodup_finRange t)
  have hP₀_cov : ∀ v ∈ V₃, ∃ q ∈ P₀, q.1 = v := by
    intro v hv
    rcases (mem_iff_exists_listAt dℓ V₃ v).mp hv with ⟨i, hi⟩
    exact ⟨(listAt dℓ V₃ i.val, φV3 i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hi⟩
  have hP₀_V3 : ∀ q ∈ P₀, q.1 ∈ V₃ := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
    exact listAt_mem dℓ V₃ i.val i.isLt
  have hP₀_edge : ∀ p1 ∈ P₀, ∀ p2 ∈ P₀, H.adj p1.1 p2.1 = true → R.adj p1.2 p2.2 = false := by
    intro p1 hp1 p2 hp2 hadj
    rcases List.mem_map.mp hp1 with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨j, _, rfl⟩
    exact hφV3_maps i j hadj
  have hRdeg : ∀ y : Fin p, R.deg y ≤ I.length := fun y =>
    hImax _ (R.deg_le_indep_of_triangleFree htf y)
  -- Clean lookup helper for neighbor images in P₀
  let ψ₃ (v : Fin ℓ) : Fin p :=
    (P₀.find? (fun q => decide (q.1 = v))).elim dP Prod.snd
  have hψ₃_spec : ∀ v : Fin ℓ, ∀ q ∈ P₀, q.1 = v → ψ₃ v = q.2 := by
    intro v q hq hqv
    suffices h : ∀ (K : List (Fin ℓ × Fin p)), (K.map Prod.fst).Nodup →
        q ∈ K → q.1 = v → (K.find? (fun p => decide (p.1 = v))).elim dP Prod.snd = q.2 from
      h P₀ hP₀_1 hq hqv
    intro K hKnd hqK hqv'
    induction K with
    | nil => cases hqK
    | cons a as ih =>
      have hk := List.nodup_cons.mp hKnd
      rcases List.mem_cons.mp hqK with rfl | hqas
      · simp [hqv']
      · have hne : a.1 ≠ v := fun heq => by
          apply hk.1
          rw [heq, ← hqv']
          exact List.mem_map.mpr ⟨q, hqas, rfl⟩
        simp only [List.find?, hne, decide_false]
        exact ih hk.2 hqas
  have hextend : ∀ (L : List (Fin ℓ)) (P : List (Fin ℓ × Fin p)),
      L.Nodup → (∀ u ∈ L, u ∈ S₂) →
      (P.map Prod.fst).Nodup → (P.map Prod.snd).Nodup →
      (∀ u ∈ L, ∀ q ∈ P, q.1 ≠ u) →
      P.length + L.length ≤ ℓ →
      ∃ P' : List (Fin ℓ × Fin p),
        (P'.map Prod.fst).Nodup ∧ (P'.map Prod.snd).Nodup ∧
        (∀ q ∈ P, q ∈ P') ∧
        (∀ u ∈ L, ∃ q ∈ P', q.1 = u) ∧
        (∀ q ∈ P', q ∉ P →
          q.1 ∈ S₂ ∧
          R.adj (ψ₃ (s2Nbr1 H hℓ_pos q.1)) q.2 = false ∧
          R.adj (ψ₃ (s2Nbr2 H hℓ_pos q.1)) q.2 = false) := by
    intro L
    induction L with
    | nil =>
      intro P _ _ hP1 hP2 _ _
      refine ⟨P, hP1, hP2, fun _ h => h, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h1 h2; exact absurd h1 h2
    | cons u us ih =>
      intro P hLnd hLS₂ hP1 hP2 hdisj hlen
      have hnd_u := List.nodup_cons.mp hLnd
      have huS₂ : u ∈ S₂ := hLS₂ u List.mem_cons_self
      let a := s2Nbr1 H hℓ_pos u
      let b := s2Nbr2 H hℓ_pos u
      let used := P.map Prod.snd
      let Na := (List.finRange p).filter fun z => R.adj (ψ₃ a) z
      let Nb := (List.finRange p).filter fun z => R.adj (ψ₃ b) z
      let forb := used ++ Na ++ Nb
      have hforb_lt : forb.length < (List.finRange p).length := by
        have h1 : used.length = P.length := by simp [used]
        have h2 : Na.length ≤ I.length := hRdeg (ψ₃ a)
        have h3 : Nb.length ≤ I.length := hRdeg (ψ₃ b)
        have hP_lt : P.length < ℓ := by simp only [List.length_cons] at hlen; omega
        have h4 : forb.length = used.length + Na.length + Nb.length := by
          simp only [forb, List.length_append]
        rw [List.length_finRange]
        omega
      rcases exists_mem_not_mem_of_length_lt (List.finRange p) forb (List.nodup_finRange p) hforb_lt with
        ⟨z, _, hz_not⟩
      have hz_used : z ∉ P.map Prod.snd := fun hm =>
        hz_not (List.mem_append_left _ (List.mem_append_left _ hm))
      have hza : R.adj (ψ₃ a) z = false := by
        by_cases hbad : R.adj (ψ₃ a) z = true
        · exfalso; exact hz_not (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange z, hbad⟩)))
        · cases hv : R.adj (ψ₃ a) z <;> simp_all
      have hzb : R.adj (ψ₃ b) z = false := by
        by_cases hbad : R.adj (ψ₃ b) z = true
        · exfalso; exact hz_not (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange z, hbad⟩))
        · cases hv : R.adj (ψ₃ b) z <;> simp_all
      have hu_nP : u ∉ P.map Prod.fst := fun hm => by
        rcases List.mem_map.mp hm with ⟨q, hqP, hqu⟩
        exact hdisj u List.mem_cons_self q hqP hqu
      have hP'1 : (((u, z) :: P).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hu_nP, hP1⟩
      have hP'2 : (((u, z) :: P).map Prod.snd).Nodup := List.nodup_cons.mpr ⟨hz_used, hP2⟩
      have hdisj' : ∀ w ∈ us, ∀ q ∈ (u, z) :: P, q.1 ≠ w := by
        intro w hw q hq
        rcases List.mem_cons.mp hq with rfl | hqP
        · exact fun heq => by have : u = w := heq; exact hnd_u.1 (this ▸ hw)
        · exact hdisj w (List.mem_cons_of_mem _ hw) q hqP
      rcases ih ((u, z) :: P) hnd_u.2 (fun w hw => hLS₂ w (List.mem_cons_of_mem _ hw))
          hP'1 hP'2 hdisj' (by simp only [List.length_cons] at hlen ⊢; omega) with
        ⟨P', h1', h2', hsub', hcov', hnew'⟩
      refine ⟨P', h1', h2', fun q hq => hsub' q (List.mem_cons_of_mem _ hq), ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with heqw | hwus
        · subst heqw; exact ⟨(w, z), hsub' _ List.mem_cons_self, rfl⟩
        · exact hcov' w hwus
      · intro q hqP' hqnP
        by_cases hquz : q = (u, z)
        · subst hquz
          exact ⟨huS₂, hza, hzb⟩
        · have hqnP' : q ∉ (u, z) :: P := fun hmem => by
            rcases List.mem_cons.mp hmem with rfl | hqP
            · exact hquz rfl
            · exact hqnP hqP
          exact hnew' q hqP' hqnP'
  have hdisj0 : ∀ u ∈ S₂, ∀ q ∈ P₀, q.1 ≠ u := by
    intro u hu q hq heq
    have hqV3 : q.1 ∈ V₃ := hP₀_V3 q hq
    rw [heq] at hqV3
    simp only [V₃, coreV3, S₂, coreS2, List.mem_filter, decide_eq_true_eq] at hu hqV3
    omega
  rcases hextend S₂ P₀ hS₂_nd (fun _ h => h) hP₀_1 hP₀_2 hdisj0
      (by
        change P₀.length + (coreS2 H).length ≤ ℓ
        rw [hP₀_len]
        exact Nat.le_of_eq hts) with
    ⟨P_all, hPall1, hPall2, hP0sub, hS2cov, hPall_new⟩
  have hPall_cov : ∀ v : Fin ℓ, ∃ q ∈ P_all, q.1 = v := by
    intro v
    have hv_or : v ∈ V₃ ∨ v ∈ S₂ := by
      have := hmc.2.2.2.1 v
      by_cases h2 : H.deg v = 2
      · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange v, by simp [h2]⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange v, by simp only [decide_eq_true_eq]; omega⟩)
    rcases hv_or with hvV3 | hvS2
    · rcases hP₀_cov v hvV3 with ⟨q, hq0, hqv⟩
      exact ⟨q, hP0sub q hq0, hqv⟩
    · exact hS2cov v hvS2
  rcases list_to_fin_inj_of_pairs P_all hPall1 hPall2 hPall_cov with ⟨ψ, hψ_inj, hψ_mem⟩
  refine ⟨ψ, hψ_inj, fun u v huv => ?_⟩
  have hu_pair := hψ_mem u
  have hv_pair := hψ_mem v
  by_cases hu0 : (u, ψ u) ∈ P₀ <;> by_cases hv0 : (v, ψ v) ∈ P₀
  · exact hP₀_edge (u, ψ u) hu0 (v, ψ v) hv0 huv
  · have hv_prop := hPall_new (v, ψ v) hv_pair hv0
    have hu_V3 : u ∈ V₃ := hP₀_V3 _ hu0
    have hnbr := s2Nbr_props H hmc hℓ_pos v hv_prop.1
    have hua : H.adj v u = true := by rw [H.symm]; exact huv
    have hu_psi : ψ₃ u = ψ u := hψ₃_spec u _ hu0 rfl
    rcases hnbr.2.2.2.2.2 u hua with rfl | rfl
    · rw [← hu_psi]; exact hv_prop.2.1
    · rw [← hu_psi]; exact hv_prop.2.2
  · have hu_prop := hPall_new (u, ψ u) hu_pair hu0
    have hnbr := s2Nbr_props H hmc hℓ_pos u hu_prop.1
    have hv_psi : ψ₃ v = ψ v := hψ₃_spec v _ hv0 rfl
    rw [R.symm]
    rcases hnbr.2.2.2.2.2 v huv with rfl | rfl
    · rw [← hv_psi]; exact hu_prop.2.1
    · rw [← hv_psi]; exact hu_prop.2.2
  · exfalso
    have hu_prop := hPall_new (u, ψ u) hu_pair hu0
    have hv_prop := hPall_new (v, ψ v) hv_pair hv0
    have hdu : H.deg u = 2 := by simp only [S₂, coreS2, List.mem_filter, decide_eq_true_eq] at hu_prop; exact hu_prop.1.2
    have hdv : H.deg v = 2 := by simp only [S₂, coreS2, List.mem_filter, decide_eq_true_eq] at hv_prop; exact hv_prop.1.2
    exact hmc.2.2.2.2 u v huv hdu hdv

theorem greedy_matching_of_deg_ge {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) (r : Nat) :
    ∀ (U : List α) (V : List β), U.Nodup → V.Nodup → r ≤ U.length →
      (∀ u ∈ U, r ≤ (V.filter fun v => E u v).length) →
      ∃ M : List (α × β), M.length = r ∧ (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
        (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V ∧ E p.1 p.2 = true) := by
  induction r with
  | zero =>
    intro U V _ _ _ _
    exact ⟨[], rfl, List.nodup_nil, List.nodup_nil, fun _ h => by cases h⟩
  | succ r ih =>
    intro U V hU hV hr hdeg
    cases U with
    | nil => simp at hr
    | cons u us =>
      have hU' := List.nodup_cons.mp hU
      have hdeg_u := hdeg u List.mem_cons_self
      have hne : (V.filter fun v => E u v) ≠ [] := by
        intro h; rw [h] at hdeg_u; simp at hdeg_u
      rcases List.exists_mem_of_ne_nil _ hne with ⟨v, hv⟩
      have hv_mem := List.mem_filter.mp hv
      have hdeg_rem : ∀ x ∈ us, r ≤ ((V.erase v).filter fun y => E x y).length := by
        intro x hx
        have h1 := hdeg x (List.mem_cons_of_mem _ hx)
        have h2 := filter_length_erase_ge V (fun y => E x y) v
        omega
      rcases ih us (V.erase v) hU'.2 (hV.erase v) (by simp at hr; omega) hdeg_rem with
        ⟨M, hMlen, hM1, hM2, hMmem⟩
      refine ⟨(u, v) :: M, by simp [hMlen], ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hM1⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨q, hqM, hqu⟩
        have hqu' : u = q.1 := hqu.symm
        exact hU'.1 (hqu' ▸ (hMmem q hqM).1)
      · refine List.nodup_cons.mpr ⟨?_, hM2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨q, hqM, hqv⟩
        exact notMem_erase_of_nodup hV (hqv ▸ (hMmem q hqM).2.1)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpM
        · exact ⟨List.mem_cons_self, hv_mem.1, hv_mem.2⟩
        · have hm := hMmem p hpM
          exact ⟨List.mem_cons_of_mem _ hm.1, List.mem_of_mem_erase hm.2.1, hm.2.2⟩

theorem nodup_fst_fun {α β : Type} (M : List (α × β)) (h1 : (M.map Prod.fst).Nodup)
    {a : α} {y z : β} (hy : (a, y) ∈ M) (hz : (a, z) ∈ M) : y = z :=
  nodup_snd_inj (M.map fun p => (p.2, p.1))
    (by rw [List.map_map]; exact h1)
    (List.mem_map.mpr ⟨(a, y), hy, rfl⟩) (List.mem_map.mpr ⟨(a, z), hz, rfl⟩)

theorem embed_core_from_matching {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (I : List (Fin p)) (hI : R.IsIndep I)
    (hp_pos : 0 < p) (hMlt : I.length < ℓ)
    (φV3 : List (Fin ℓ × Fin p))
    (hV3_len : φV3.length = (coreV3 H).length)
    (hV3_1 : (φV3.map Prod.fst).Nodup) (hV3_2 : (φV3.map Prod.snd).Nodup)
    (hV3_mem : ∀ q ∈ φV3, q.1 ∈ coreV3 H ∧ q.2 ∈ I)
    (Mat : List (Fin ℓ × Fin p))
    (hMat_len : Mat.length = ℓ - I.length)
    (hMat_1 : (Mat.map Prod.fst).Nodup) (hMat_2 : (Mat.map Prod.snd).Nodup)
    (hMat_mem : ∀ q ∈ Mat, q.1 ∈ coreS2 H ∧ q.2 ∉ I)
    (hMat_adj : ∀ q ∈ Mat, ∀ q1 ∈ φV3, ∀ q2 ∈ φV3,
      q1.1 = s2Nbr1 H (by have := hmc.1; omega) q.1 →
      q2.1 = s2Nbr2 H (by have := hmc.1; omega) q.1 →
      R.adj q1.2 q.2 = false ∧ R.adj q2.2 q.2 = false) :
    H.EmbedsInCompl R := by
  have hℓ_pos : 0 < ℓ := by have := hmc.1; omega
  letI : Inhabited (Fin p) := ⟨⟨0, hp_pos⟩⟩
  rcases core_params H hmc with ⟨hS₂_nd, hV₃_nd, hts, _, _, _, _, _⟩
  let S₂ := coreS2 H
  let V₃ := coreV3 H
  have hV₃_cov : ∀ v ∈ V₃, ∃ q ∈ φV3, q.1 = v := by
    intro v hv
    apply Classical.byContradiction
    intro hno
    have hsub := length_le_of_nodup_subset (φV3.map Prod.fst) (V₃.erase v) hV3_1 (fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact mem_erase_of_ne (hV3_mem q hq).1 (fun heq => hno ⟨q, hq, heq⟩))
    have her := length_erase_of_mem hv
    have hlen : (φV3.map Prod.fst).length = φV3.length := by simp
    dsimp only [V₃] at hsub her ⊢
    omega
  let S_rem := S₂.filter fun u => !(u ∈ Mat.map Prod.fst)
  let I_rem := I.filter fun x => !(x ∈ φV3.map Prod.snd)
  have hSrem_nd : S_rem.Nodup := hS₂_nd.filter _
  have hIrem_nd : I_rem.Nodup := hI.1.filter _
  have hSrem_len : S_rem.length = S₂.length - Mat.length := by
    have hpart := filter_add_filter_not S₂ (fun u => decide (u ∈ Mat.map Prod.fst))
    have heq1 : (S₂.filter fun u => decide (u ∈ Mat.map Prod.fst)).length = Mat.length := by
      have h1 : (S₂.filter fun u => decide (u ∈ Mat.map Prod.fst)).length ≤ (Mat.map Prod.fst).length :=
        length_le_of_nodup_subset _ _ (hS₂_nd.filter _) (fun u hu => by
          simp only [List.mem_filter, decide_eq_true_eq] at hu; exact hu.2)
      have h2 : (Mat.map Prod.fst).length ≤ (S₂.filter fun u => decide (u ∈ Mat.map Prod.fst)).length :=
        length_le_of_nodup_subset _ _ hMat_1 (fun u hu => by
          rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩
          exact List.mem_filter.mpr ⟨(hMat_mem q hq).1, by simp only [decide_eq_true_eq]; exact List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
      have hml : (Mat.map Prod.fst).length = Mat.length := by simp
      omega
    have heq2 : S_rem.length = (S₂.filter fun u => !(decide (u ∈ Mat.map Prod.fst))).length :=
      filter_length_congr S₂ _ _ (fun u _ => by simp)
    omega
  have hIrem_len : I_rem.length = I.length - φV3.length := by
    have hpart := filter_add_filter_not I (fun x => decide (x ∈ φV3.map Prod.snd))
    have heq1 : (I.filter fun x => decide (x ∈ φV3.map Prod.snd)).length = φV3.length := by
      have h1 : (I.filter fun x => decide (x ∈ φV3.map Prod.snd)).length ≤ (φV3.map Prod.snd).length :=
        length_le_of_nodup_subset _ _ (hI.1.filter _) (fun x hx => by
          simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2)
      have h2 : (φV3.map Prod.snd).length ≤ (I.filter fun x => decide (x ∈ φV3.map Prod.snd)).length :=
        length_le_of_nodup_subset _ _ hV3_2 (fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact List.mem_filter.mpr ⟨(hV3_mem q hq).2, by simp only [decide_eq_true_eq]; exact List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
      have hml : (φV3.map Prod.snd).length = φV3.length := by simp
      omega
    have heq2 : I_rem.length = (I.filter fun x => !(decide (x ∈ φV3.map Prod.snd))).length :=
      filter_length_congr I _ _ (fun x _ => by simp)
    omega
  have hSI_le : S_rem.length ≤ I_rem.length := by
    have hV_le_I : V₃.length ≤ I.length := by
      have hml : (φV3.map Prod.snd).length = φV3.length := by simp
      have hsub : (φV3.map Prod.snd).length ≤ I.length :=
        length_le_of_nodup_subset _ _ hV3_2 (fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; exact (hV3_mem q hq).2)
      dsimp only [V₃]
      omega
    dsimp only [V₃, S₂] at *
    omega
  rcases fin_inject_of_card_le S_rem I_rem hSrem_nd hIrem_nd hSI_le with
    ⟨MatI, _, hMatI1, hMatI2, hMatImem, hMatIcov⟩
  let P_all := φV3 ++ Mat ++ MatI
  have hPall1 : (P_all.map Prod.fst).Nodup := by
    dsimp only [P_all]
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨hV3_1, hMat_1, fun a ha b hb heq_ab => ?_⟩, hMatI1, fun a ha b hb heq_ab => ?_⟩
    · rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
      rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
      have h1 : 3 ≤ H.deg p1.1 := by
        have hv1 := (hV3_mem p1 hp1).1
        simp only [coreV3, List.mem_filter, decide_eq_true_eq] at hv1
        exact hv1.2
      have h2 : H.deg p2.1 = 2 := by
        have hs1 := (hMat_mem p2 hp2).1
        simp only [coreS2, List.mem_filter, decide_eq_true_eq] at hs1
        exact hs1.2
      rw [heq_ab] at h1; omega
    · rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
      have hp2m := (List.mem_filter.mp (hMatImem p2 hp2).1)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hp2m
      rcases List.mem_append.mp ha with ha1 | ha2
      · rcases List.mem_map.mp ha1 with ⟨p1, hp1, rfl⟩
        have h1 : 3 ≤ H.deg p1.1 := by
          have hv1 := (hV3_mem p1 hp1).1
          simp only [coreV3, List.mem_filter, decide_eq_true_eq] at hv1
          exact hv1.2
        have h2 : H.deg p2.1 = 2 := by
          have hs1 : p2.1 ∈ coreS2 H := hp2m.1
          simp only [coreS2, List.mem_filter, decide_eq_true_eq] at hs1
          exact hs1.2
        rw [heq_ab] at h1; omega
      · exact hp2m.2 (heq_ab ▸ ha2)
  have hPall2 : (P_all.map Prod.snd).Nodup := by
    dsimp only [P_all]
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨hV3_2, hMat_2, fun a ha b hb heq => ?_⟩, hMatI2, fun a ha b hb heq => ?_⟩
    · rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
      rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
      exact (hMat_mem p2 hp2).2 (heq ▸ (hV3_mem p1 hp1).2)
    · rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
      have hp2m := (List.mem_filter.mp (hMatImem p2 hp2).2)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hp2m
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact hp2m.2 (heq ▸ ha1)
      · rcases List.mem_map.mp ha2 with ⟨p1, hp1, rfl⟩
        exact (hMat_mem p1 hp1).2 (heq.symm ▸ hp2m.1)
  have hPall_cov : ∀ v : Fin ℓ, ∃ q ∈ P_all, q.1 = v := by
    intro v
    have hv_or : v ∈ V₃ ∨ v ∈ S₂ := by
      have := hmc.2.2.2.1 v
      by_cases h2 : H.deg v = 2
      · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange v, by simp [h2]⟩)
      · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange v, by simp only [decide_eq_true_eq]; omega⟩)
    rcases hv_or with hvV3 | hvS2
    · rcases hV₃_cov v hvV3 with ⟨q, hq, hqv⟩
      exact ⟨q, List.mem_append_left _ (List.mem_append_left _ hq), hqv⟩
    · by_cases hvM : v ∈ Mat.map Prod.fst
      · rcases List.mem_map.mp hvM with ⟨q, hq, hqv⟩
        exact ⟨q, List.mem_append_left _ (List.mem_append_right _ hq), hqv⟩
      · have hv_rem : v ∈ S_rem := List.mem_filter.mpr ⟨hvS2, by simp [hvM]⟩
        rcases hMatIcov v hv_rem with ⟨q, hq, hqv⟩
        exact ⟨q, List.mem_append_right _ hq, hqv⟩
  rcases list_to_fin_inj_of_pairs P_all hPall1 hPall2 hPall_cov with ⟨ψ, hψ_inj, hψ_mem⟩
  refine ⟨ψ, hψ_inj, fun u v huv => ?_⟩
  have hmem_in_I : ∀ (w : Fin ℓ), ((w, ψ w) ∈ φV3 ∨ (w, ψ w) ∈ MatI) → ψ w ∈ I := by
    intro w hw
    rcases hw with hw1 | hw2
    · exact (hV3_mem _ hw1).2
    · exact (List.mem_filter.mp (hMatImem _ hw2).2).1
  have hu_all := hψ_mem u
  have hv_all := hψ_mem v
  rcases List.mem_append.mp hu_all with hu12 | hu3
  · rcases List.mem_append.mp hu12 with hu1 | hu2
    · rcases List.mem_append.mp hv_all with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · exact hI.2 _ (hmem_in_I u (Or.inl hu1)) _ (hmem_in_I v (Or.inl hv1))
        · have hnbr := s2Nbr_props H hmc hℓ_pos v (hMat_mem _ hv2).1
          rcases hV₃_cov (s2Nbr1 H hℓ_pos v) hnbr.2.2.2.1 with ⟨q1, hq1, hq1v⟩
          rcases hV₃_cov (s2Nbr2 H hℓ_pos v) hnbr.2.2.2.2.1 with ⟨q2, hq2, hq2v⟩
          have hadj_m := hMat_adj _ hv2 q1 hq1 q2 hq2 hq1v hq2v
          have hvu : H.adj v u = true := by rw [H.symm]; exact huv
          have hq_eq : ∀ q ∈ φV3, q.1 = u → q.2 = ψ u := fun q hq hqu =>
            nodup_fst_fun P_all hPall1 (by rw [← hqu]; exact List.mem_append_left _ (List.mem_append_left _ hq)) hu_all
          rcases hnbr.2.2.2.2.2 u hvu with rfl | rfl
          · rw [← hq_eq q1 hq1 hq1v]; exact hadj_m.1
          · rw [← hq_eq q2 hq2 hq2v]; exact hadj_m.2
      · exact hI.2 _ (hmem_in_I u (Or.inl hu1)) _ (hmem_in_I v (Or.inr hv3))
    · rcases List.mem_append.mp hv_all with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · have hnbr := s2Nbr_props H hmc hℓ_pos u (hMat_mem _ hu2).1
          rcases hV₃_cov (s2Nbr1 H hℓ_pos u) hnbr.2.2.2.1 with ⟨q1, hq1, hq1u⟩
          rcases hV₃_cov (s2Nbr2 H hℓ_pos u) hnbr.2.2.2.2.1 with ⟨q2, hq2, hq2u⟩
          have hadj_m := hMat_adj _ hu2 q1 hq1 q2 hq2 hq1u hq2u
          have hq_eq : ∀ q ∈ φV3, q.1 = v → q.2 = ψ v := fun q hq hqv =>
            nodup_fst_fun P_all hPall1 (by rw [← hqv]; exact List.mem_append_left _ (List.mem_append_left _ hq)) hv_all
          rw [R.symm]
          rcases hnbr.2.2.2.2.2 v huv with rfl | rfl
          · rw [← hq_eq q1 hq1 hq1u]; exact hadj_m.1
          · rw [← hq_eq q2 hq2 hq2u]; exact hadj_m.2
        · exfalso
          have hdu : H.deg u = 2 := by
            have := (hMat_mem _ hu2).1
            simp only [coreS2, List.mem_filter, decide_eq_true_eq] at this; exact this.2
          have hdv : H.deg v = 2 := by
            have := (hMat_mem _ hv2).1
            simp only [coreS2, List.mem_filter, decide_eq_true_eq] at this; exact this.2
          exact hmc.2.2.2.2 u v huv hdu hdv
      · exfalso
        have hdu : H.deg u = 2 := by
          have := (hMat_mem _ hu2).1
          simp only [coreS2, List.mem_filter, decide_eq_true_eq] at this; exact this.2
        have hdv : H.deg v = 2 := by
          have hv2' : v ∈ (List.finRange ℓ).filter (fun w => decide (H.deg w = 2)) := (List.mem_filter.mp (hMatImem _ hv3).1).1
          exact decide_eq_true_eq.mp (List.mem_filter.mp hv2').2
        exact hmc.2.2.2.2 u v huv hdu hdv
  · rcases List.mem_append.mp hv_all with hv12 | hv3
    · rcases List.mem_append.mp hv12 with hv1 | hv2
      · exact hI.2 _ (hmem_in_I u (Or.inr hu3)) _ (hmem_in_I v (Or.inl hv1))
      · exfalso
        have hdu : H.deg u = 2 := by
          have hu2' : u ∈ (List.finRange ℓ).filter (fun w => decide (H.deg w = 2)) := (List.mem_filter.mp (hMatImem _ hu3).1).1
          exact decide_eq_true_eq.mp (List.mem_filter.mp hu2').2
        have hdv : H.deg v = 2 := by
          have := (hMat_mem _ hv2).1
          simp only [coreS2, List.mem_filter, decide_eq_true_eq] at this; exact this.2
        exact hmc.2.2.2.2 u v huv hdu hdv
    · exact hI.2 _ (hmem_in_I u (Or.inr hu3)) _ (hmem_in_I v (Or.inr hv3))

theorem filter_and_not_length_ge {α : Type} (L : List α) (p q : α → Bool) :
    L.length ≤ (L.filter fun y => !(p y) && !(q y)).length + (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

theorem sum_map_ite_eq_sum_filter {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    (L.map fun x => if p x then f x else 0).sum = ((L.filter p).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, List.map_cons, List.sum_cons, ih]

theorem erase_of_not_mem {α : Type} [DecidableEq α] (L : List α) (a : α) (ha : a ∉ L) :
    L.erase a = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hbeq : (x == a) = false := by
      cases hv : (x == a)
      · rfl
      · exact absurd (beq_iff_eq.mp hv) hne
    simp only [List.erase_cons, hbeq]
    exact congrArg (x :: ·) (ih (fun h => ha (List.mem_cons_of_mem _ h)))

theorem filter_erase_comm {α : Type} [DecidableEq α] (L : List α) (p : α → Bool) (a : α) :
    (L.erase a).filter p = (L.filter p).erase a := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · have hbeq : (x == a) = true := beq_iff_eq.mpr hxa
      simp only [hbeq, ↓reduceIte]
      cases hp : p x
      · have hna : a ∉ xs.filter p := fun h => by
          have := (List.mem_filter.mp h).2
          rw [← hxa, hp] at this; cases this
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        exact (erase_of_not_mem _ _ hna).symm
      · simp only [List.filter_cons, hp, ↓reduceIte, List.erase_cons, hbeq]
    · have hbeq : (x == a) = false := by
        cases hv : (x == a)
        · rfl
        · exact absurd (beq_iff_eq.mp hv) hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hp : p x
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [List.filter_cons, hp, ↓reduceIte, List.erase_cons, hbeq, Bool.false_eq_true, ih]

def posIn {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | y :: ys, x => if x = y then 0 else posIn ys x + 1

theorem posIn_lt {α : Type} [DecidableEq α] (L : List α) (x : α) (hx : x ∈ L) :
    posIn L x < L.length := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [posIn, List.length_cons]
    split
    · omega
    · next hne =>
      rcases List.mem_cons.mp hx with rfl | hys
      · exact absurd rfl hne
      · have := ih hys; omega

theorem listAt_posIn {α : Type} [DecidableEq α] (d : α) (L : List α) (x : α) (hx : x ∈ L) :
    listAt d L (posIn L x) = x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [posIn]
    split
    · next heq => simp [listAt, heq]
    · next hne =>
      rcases List.mem_cons.mp hx with rfl | hys
      · exact absurd rfl hne
      · simp only [listAt]
        exact ih hys

theorem getD_eq_listAt {α : Type} (d : α) (L : List α) :
    ∀ k, k < L.length → L.getD k d = listAt d L k := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons y ys ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [listAt, List.getD_cons_succ]
      exact ih k' (by omega)

def lookupPair {α β : Type} [DecidableEq α] (d : β) : List (α × β) → α → β
  | [], _ => d
  | (a, b) :: xs, x => if x = a then b else lookupPair d xs x

theorem lookupPair_mem_snd {α β : Type} [DecidableEq α] (d : β) (P : List (α × β))
    (hnd : (P.map Prod.fst).Nodup) (q : α × β) (hq : q ∈ P) :
    lookupPair d P q.1 = q.2 := by
  induction P with
  | nil => cases hq
  | cons p ps ih =>
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hq with rfl | hqps
    · simp [lookupPair]
    · have hne : q.1 ≠ p.1 := fun heq => hnd'.1 (heq ▸ List.mem_map.mpr ⟨q, hqps, rfl⟩)
      simp only [lookupPair, hne, ↓reduceIte]
      exact ih hnd'.2 hqps

theorem s2_filter_not_adj_length_ge {ℓ k : Nat} (H : SimpleGraph ℓ) (hmc : H.IsMinCore k)
    (hℓ_pos : 0 < ℓ) (A B : List (Fin ℓ))
    (hpart : ∀ v ∈ coreV3 H, v ∈ A ∨ v ∈ B) :
    (coreS2 H).length ≤
      ((coreS2 H).filter fun u =>
        decide (s2Nbr1 H hℓ_pos u ∈ B) && decide (s2Nbr2 H hℓ_pos u ∈ B)).length +
      (A.map H.deg).sum := by
  let S₂ := coreS2 H
  have hS₂_nd : S₂.Nodup := (List.nodup_finRange ℓ).filter _
  let pred : Fin ℓ → Bool := fun u =>
    decide (s2Nbr1 H hℓ_pos u ∈ B) && decide (s2Nbr2 H hℓ_pos u ∈ B)
  let S_bad := S₂.filter fun u => !(pred u)
  have hpart_len := filter_add_filter_not S₂ pred
  let E_all := A.flatMap fun v => (List.finRange ℓ).filter fun u => H.adj v u
  have hsub : ∀ u ∈ S_bad, u ∈ E_all := by
    intro u hu
    have hu' := List.mem_filter.mp hu
    have huS2 : u ∈ S₂ := hu'.1
    have hnbr := s2Nbr_props H hmc hℓ_pos u huS2
    have hnot := hu'.2
    by_cases h1 : s2Nbr1 H hℓ_pos u ∈ B
    · by_cases h2 : s2Nbr2 H hℓ_pos u ∈ B
      · exfalso; simp [pred, h1, h2] at hnot
      · have hbA : s2Nbr2 H hℓ_pos u ∈ A := by
          rcases hpart _ hnbr.2.2.2.2.1 with hA | hB
          · exact hA
          · exact absurd hB h2
        refine List.mem_flatMap.mpr ⟨s2Nbr2 H hℓ_pos u, hbA, List.mem_filter.mpr ⟨List.mem_finRange u, ?_⟩⟩
        rw [H.symm]; exact hnbr.2.1
    · have haA : s2Nbr1 H hℓ_pos u ∈ A := by
        rcases hpart _ hnbr.2.2.2.1 with hA | hB
        · exact hA
        · exact absurd hB h1
      refine List.mem_flatMap.mpr ⟨s2Nbr1 H hℓ_pos u, haA, List.mem_filter.mpr ⟨List.mem_finRange u, ?_⟩⟩
      rw [H.symm]; exact hnbr.1
  have hbad_le : S_bad.length ≤ E_all.length :=
    length_le_of_nodup_subset S_bad E_all (hS₂_nd.filter _) hsub
  have hE_len : E_all.length = (A.map H.deg).sum := by
    dsimp only [E_all]
    rw [length_flatMap_eq_sum]
    rfl
  dsimp only [S₂, pred, S_bad] at hpart_len hbad_le
  omega

theorem cauchy_schwarz_wfn_total {p : Nat} (R : SimpleGraph p)
    (W I_high : List (Fin p)) (_hIh_nd : I_high.Nodup)
    (m_lower : Nat) (hm_pos : W.length ≤ I_high.length * m_lower)
    (hdeg : ∀ a ∈ I_high, m_lower ≤ (W.filter fun y => !(R.adj a y)).length) :
    let wfn : Fin p → Fin p → Nat := fun a b => (W.filter fun y => !(R.adj a y) && !(R.adj b y)).length
    let totalW := (I_high.map fun a => ((I_high.erase a).map fun b => wfn a b).sum).sum
    I_high.length * m_lower * (I_high.length * m_lower - W.length) ≤ W.length * totalW := by
  intro wfn totalW
  let c : Fin p → Nat := fun y => (I_high.filter fun a => !(R.adj a y)).length
  have hc_sum_eq : (W.map c).sum = (I_high.map fun a => (W.filter fun y => !(R.adj a y)).length).sum := by
    calc (W.map c).sum
        = (W.map fun y => (I_high.map fun a => if !(R.adj a y) then 1 else 0).sum).sum := by
          congr 1; apply List.map_congr_left; intro y _; exact filter_length_eq_sum_ite _ _
      _ = (I_high.map fun a => (W.map fun y => if !(R.adj a y) then 1 else 0).sum).sum :=
          sum_sum_swap W I_high _
      _ = (I_high.map fun a => (W.filter fun y => !(R.adj a y)).length).sum := by
          congr 1; apply List.map_congr_left; intro a _; exact (filter_length_eq_sum_ite _ _).symm
  have hc_ge : I_high.length * m_lower ≤ (W.map c).sum := by
    rw [hc_sum_eq]
    exact const_le_sum_map I_high (fun a => (W.filter fun y => !(R.adj a y)).length) m_lower hdeg
  have htot_eq : totalW = (W.map fun y => c y * (c y - 1)).sum := by
    have h1 : totalW =
        (I_high.map fun a => ((I_high.erase a).map fun b =>
          (W.map fun y => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum).sum := by
      dsimp only [totalW, wfn]
      congr 1; apply List.map_congr_left; intro a _
      congr 1; apply List.map_congr_left; intro b _; exact filter_length_eq_sum_ite _ _
    have h2 : totalW =
        (I_high.map fun a => (W.map fun y =>
          ((I_high.erase a).map fun b => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum).sum := by
      rw [h1]
      congr 1; apply List.map_congr_left; intro a _; exact sum_sum_swap (I_high.erase a) W _
    have h3 : totalW =
        (W.map fun y => (I_high.map fun a =>
          ((I_high.erase a).map fun b => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum).sum := by
      rw [h2]; exact sum_sum_swap I_high W _
    rw [h3]
    congr 1; apply List.map_congr_left; intro y _
    have hinner : (I_high.map fun a =>
        ((I_high.erase a).map fun b => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum =
        (I_high.map fun a => if !(R.adj a y) then ((I_high.erase a).filter fun b => !(R.adj b y)).length else 0).sum := by
      congr 1; apply List.map_congr_left; intro a _
      cases ha : R.adj a y
      · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
        exact (filter_length_eq_sum_ite (I_high.erase a) (fun b => !(R.adj b y))).symm
      · simp [sum_map_const]
    rw [hinner, sum_map_ite_eq_sum_filter]
    have hconst : ((I_high.filter fun a => !(R.adj a y)).map fun a =>
        ((I_high.erase a).filter fun b => !(R.adj b y)).length).sum =
        ((I_high.filter fun a => !(R.adj a y)).map fun _ => c y - 1).sum := by
      congr 1; apply List.map_congr_left; intro a ha
      rw [filter_erase_comm I_high (fun b => !(R.adj b y)) a]
      have her := length_erase_of_mem ha
      dsimp only [c]
      omega
    rw [hconst, sum_map_const]
  have hsq_eq : (W.map fun y => c y * c y).sum = totalW + (W.map c).sum := by
    rw [htot_eq, ← sum_map_add]
    congr 1; apply List.map_congr_left; intro y _
    cases hy : c y with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have hcs := list_cauchy_schwarz W c
  rw [hsq_eq, Nat.mul_add] at hcs
  let Ssum := (W.map c).sum
  have hcs' : Ssum * Ssum ≤ W.length * totalW + W.length * Ssum := hcs
  have hS_ge_W : W.length ≤ Ssum := Nat.le_trans hm_pos hc_ge
  have hsub1 : Ssum * (Ssum - W.length) ≤ W.length * totalW := by
    rw [Nat.mul_sub_left_distrib]
    have : W.length * Ssum = Ssum * W.length := Nat.mul_comm _ _
    omega
  have hsub2 : I_high.length * m_lower * (I_high.length * m_lower - W.length) ≤ Ssum * (Ssum - W.length) :=
    Nat.mul_le_mul hc_ge (Nat.sub_le_sub_right hc_ge W.length)
  exact Nat.le_trans hsub2 hsub1

/-- Exact-sum variant of `cauchy_schwarz_wfn_total` using `S_sum = Σ_{a ∈ I_sub} u(a)` directly. -/
theorem cauchy_schwarz_wfn_total_sum {p : Nat} (R : SimpleGraph p)
    (W I_sub : List (Fin p))
    (_hS_pos : W.length ≤ (I_sub.map fun a => (W.filter fun y => !(R.adj a y)).length).sum) :
    let wfn : Fin p → Fin p → Nat := fun a b => (W.filter fun y => !(R.adj a y) && !(R.adj b y)).length
    let S_sum := (I_sub.map fun a => (W.filter fun y => !(R.adj a y)).length).sum
    let totalW := (I_sub.map fun a => ((I_sub.erase a).map fun b => wfn a b).sum).sum
    S_sum * (S_sum - W.length) ≤ W.length * totalW := by
  intro wfn S_sum totalW
  let c : Fin p → Nat := fun y => (I_sub.filter fun a => !(R.adj a y)).length
  have hc_sum_eq : (W.map c).sum = S_sum := by
    calc (W.map c).sum
        = (W.map fun y => (I_sub.map fun a => if !(R.adj a y) then 1 else 0).sum).sum := by
          congr 1; apply List.map_congr_left; intro y _; exact filter_length_eq_sum_ite _ _
      _ = (I_sub.map fun a => (W.map fun y => if !(R.adj a y) then 1 else 0).sum).sum :=
          sum_sum_swap W I_sub _
      _ = (I_sub.map fun a => (W.filter fun y => !(R.adj a y)).length).sum := by
          congr 1; apply List.map_congr_left; intro a _; exact (filter_length_eq_sum_ite _ _).symm
  have htot_eq : totalW = (W.map fun y => c y * (c y - 1)).sum := by
    have h1 : totalW =
        (I_sub.map fun a => ((I_sub.erase a).map fun b =>
          (W.map fun y => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum).sum := by
      dsimp only [totalW, wfn]
      congr 1; apply List.map_congr_left; intro a _
      congr 1; apply List.map_congr_left; intro b _; exact filter_length_eq_sum_ite _ _
    have h2 : totalW =
        (I_sub.map fun a => (W.map fun y =>
          ((I_sub.erase a).map fun b => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum).sum := by
      rw [h1]
      congr 1; apply List.map_congr_left; intro a _; exact sum_sum_swap (I_sub.erase a) W _
    have h3 : totalW =
        (W.map fun y => (I_sub.map fun a =>
          ((I_sub.erase a).map fun b => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum).sum := by
      rw [h2]; exact sum_sum_swap I_sub W _
    rw [h3]
    congr 1; apply List.map_congr_left; intro y _
    have hinner : (I_sub.map fun a =>
        ((I_sub.erase a).map fun b => if !(R.adj a y) && !(R.adj b y) then 1 else 0).sum).sum =
        (I_sub.map fun a => if !(R.adj a y) then ((I_sub.erase a).filter fun b => !(R.adj b y)).length else 0).sum := by
      congr 1; apply List.map_congr_left; intro a _
      cases ha : R.adj a y
      · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
        exact (filter_length_eq_sum_ite (I_sub.erase a) (fun b => !(R.adj b y))).symm
      · simp [sum_map_const]
    rw [hinner, sum_map_ite_eq_sum_filter]
    have hconst : ((I_sub.filter fun a => !(R.adj a y)).map fun a =>
        ((I_sub.erase a).filter fun b => !(R.adj b y)).length).sum =
        ((I_sub.filter fun a => !(R.adj a y)).map fun _ => c y - 1).sum := by
      congr 1; apply List.map_congr_left; intro a ha
      rw [filter_erase_comm I_sub (fun b => !(R.adj b y)) a]
      have her := length_erase_of_mem ha
      dsimp only [c]
      omega
    rw [hconst, sum_map_const]
  have hsq_eq : (W.map fun y => c y * c y).sum = totalW + (W.map c).sum := by
    rw [htot_eq, ← sum_map_add]
    congr 1; apply List.map_congr_left; intro y _
    cases hy : c y with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have hcs := list_cauchy_schwarz W c
  rw [hsq_eq, Nat.mul_add, hc_sum_eq] at hcs
  rw [Nat.mul_sub_left_distrib]
  have : W.length * S_sum = S_sum * W.length := Nat.mul_comm _ _
  omega


private theorem drop_eq_getD_cons {α : Type} (d : α) :
    ∀ (L : List α) (a : Nat), a < L.length → L.drop a = L.getD a d :: L.drop (a + 1)
  | [], _, ha => by simp at ha
  | _ :: xs, 0, _ => rfl
  | _ :: xs, a + 1, ha => by
    simp only [List.length_cons] at ha
    simpa [List.drop_succ_cons, List.getD_cons_succ] using drop_eq_getD_cons d xs a (by omega)

private theorem take_drop_map_eq_range {α β : Type} (d : α) (f : α → β) :
    ∀ (k : Nat) (L : List α) (a : Nat), a + k ≤ L.length →
      ((L.drop a).take k).map f = (List.range k).map fun i => f (L.getD (a + i) d)
  | 0, _, _, _ => by simp
  | k + 1, L, a, ha => by
    rw [drop_eq_getD_cons d L a (by omega), List.take_succ_cons, List.map_cons,
        List.range_succ_eq_map, List.map_cons, Nat.add_zero]
    congr 1
    have ih := take_drop_map_eq_range d f k L (a + 1) (by omega)
    rw [ih, List.map_map]
    apply List.map_congr_left; intro i _
    have hidx : a + (i + 1) = a + 1 + i := by omega
    simp only [Function.comp, hidx]

private theorem tuple_pairs_props {p ℓ j : Nat}
    (H_rem : List (Fin ℓ)) (W_sub : List (Fin p)) (L : List (Fin p))
    (dℓ : Fin ℓ) (dP : Fin p)
    (hH_nd : H_rem.Nodup) (hH_len : H_rem.length = j)
    (hL_len : L.length = j) (hL_nd : L.Nodup) (hL_sub : ∀ x ∈ L, x ∈ W_sub) :
    let φ₁ := H_rem.map fun v => (v, L.getD (posIn H_rem v) dP)
    φ₁.length = H_rem.length ∧
    (φ₁.map Prod.fst).Nodup ∧
    (φ₁.map Prod.snd).Nodup ∧
    (∀ q ∈ φ₁, q.1 ∈ H_rem ∧ q.2 ∈ W_sub) ∧
    (∀ v ∈ H_rem, (v, L.getD (posIn H_rem v) dP) ∈ φ₁) := by
  intro φ₁
  have hlen : φ₁.length = H_rem.length := by simp [φ₁]
  have h1 : (φ₁.map Prod.fst).Nodup := by
    have : φ₁.map Prod.fst = H_rem := by dsimp only [φ₁]; rw [List.map_map]; exact List.map_id H_rem
    rw [this]; exact hH_nd
  have h2 : (φ₁.map Prod.snd).Nodup := by
    have : ∀ K : List (Fin ℓ), K.Nodup → (∀ v ∈ K, v ∈ H_rem) →
        (K.map fun v => L.getD (posIn H_rem v) dP).Nodup := by
      intro K hKnd hKsub
      induction K with
      | nil => simp
      | cons a as ih =>
        have hk := List.nodup_cons.mp hKnd
        refine List.nodup_cons.mpr ⟨?_, ih hk.2 (fun v hv => hKsub v (List.mem_cons_of_mem _ hv))⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have haH := hKsub a List.mem_cons_self
        have hbH := hKsub b (List.mem_cons_of_mem _ hb)
        have hpa : posIn H_rem a < L.length := by rw [hL_len, ← hH_len]; exact posIn_lt H_rem a haH
        have hpb : posIn H_rem b < L.length := by rw [hL_len, ← hH_len]; exact posIn_lt H_rem b hbH
        dsimp only at hba
        rw [getD_eq_listAt dP L _ hpa, getD_eq_listAt dP L _ hpb] at hba
        have hpeq := listAt_inj dP L hL_nd _ _ hpb hpa hba
        have haeq := listAt_posIn dℓ H_rem a haH
        have hbeq := listAt_posIn dℓ H_rem b hbH
        rw [hpeq] at hbeq
        exact hk.1 ((hbeq.symm.trans haeq) ▸ hb)
    have hmap : φ₁.map Prod.snd = H_rem.map fun v => L.getD (posIn H_rem v) dP := by simp [φ₁, List.map_map]
    rw [hmap]
    exact this H_rem hH_nd (fun _ h => h)
  have hmem : ∀ q ∈ φ₁, q.1 ∈ H_rem ∧ q.2 ∈ W_sub := fun q hq => by
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    have hpv : posIn H_rem v < L.length := by rw [hL_len, ← hH_len]; exact posIn_lt H_rem v hv
    rw [getD_eq_listAt dP L _ hpv]
    exact ⟨hv, hL_sub _ (listAt_mem dP L _ hpv)⟩
  have hcov : ∀ v ∈ H_rem, (v, L.getD (posIn H_rem v) dP) ∈ φ₁ := fun v hv =>
    List.mem_map.mpr ⟨v, hv, rfl⟩
  exact ⟨hlen, h1, h2, hmem, hcov⟩

private theorem finish_embed_with_matching {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (I W : List (Fin p)) (hI : R.IsIndep I)
    (hp_pos : 0 < p) (hMlt : I.length < ℓ) (hW_nI : ∀ y ∈ W, y ∉ I)
    (φV3 : List (Fin ℓ × Fin p)) (hV3_len : φV3.length = (coreV3 H).length)
    (hV3_1 : (φV3.map Prod.fst).Nodup) (hV3_2 : (φV3.map Prod.snd).Nodup)
    (hV3_mem : ∀ q ∈ φV3, q.1 ∈ coreV3 H ∧ q.2 ∈ I)
    (Mat : List (Fin ℓ × Fin p)) (hMat_len : Mat.length = ℓ - I.length)
    (hMat_1 : (Mat.map Prod.fst).Nodup) (hMat_2 : (Mat.map Prod.snd).Nodup)
    (hMat_prop : ∀ q ∈ Mat, q.1 ∈ coreS2 H ∧ q.2 ∈ W ∧
      (let hℓ_pos : 0 < ℓ := by have := hmc.1; omega
       let dP : Fin p := ⟨0, hp_pos⟩
       !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos q.1)) q.2) &&
       !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos q.1)) q.2) = true)) :
    H.EmbedsInCompl R := by
  have hℓ_pos : 0 < ℓ := by have := hmc.1; omega
  let dP : Fin p := ⟨0, hp_pos⟩
  refine embed_core_from_matching H R hmc I hI hp_pos hMlt φV3 hV3_len hV3_1 hV3_2 hV3_mem
    Mat hMat_len hMat_1 hMat_2 (fun q hq => ⟨(hMat_prop q hq).1, hW_nI q.2 (hMat_prop q hq).2.1⟩) ?_
  intro q hq q1 hq1 q2 hq2 hq1eq hq2eq
  have he := (hMat_prop q hq).2.2
  dsimp only at he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
  have hl1 : lookupPair dP φV3 (s2Nbr1 H hℓ_pos q.1) = q1.2 := by
    rw [← hq1eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q1 hq1
  have hl2 : lookupPair dP φV3 (s2Nbr2 H hℓ_pos q.1) = q2.2 := by
    rw [← hq2eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q2 hq2
  rw [hl1, hl2] at he
  exact ⟨he.1, he.2⟩

private theorem step_win_of_cs
    (j w dm s' α β A B_j C_j B_tot C_co U_a δ_a S_win E_L totalW : Nat)
    (hwm : w ≤ j * dm) (_hj1 : 1 ≤ j) (hUa : U_a = dm + δ_a)
    (hcs : (j * dm + S_win) * (j * dm + S_win - w) ≤ w * totalW)
    (havg : s' * totalW ≤ j * (j - 1) * E_L)
    (hE1_fail : E_L ≤ α * U_a + β)
    (hBase_pos : w * (j - 1) * (α * dm + β) ≤ s' * dm * (j * dm - w))
    (hA_def : A = s' * (2 * j * dm - w))
    (hBtot_def : B_tot = j * B_j)
    (hBj_def : B_j = s' * dm * (j * dm - w) - w * (j - 1) * (α * dm + β))
    (hCco_def : C_co = j * C_j)
    (hCj_def : C_j = w * (j - 1) * α) :
    A * S_win + B_tot ≤ C_co * δ_a := by
  have htang : j * dm * (j * dm - w) + (2 * j * dm - w) * S_win ≤ w * totalW := by
    have h2dm : w ≤ 2 * j * dm := by
      have : j * dm ≤ 2 * (j * dm) := Nat.le_mul_of_pos_left _ (by omega)
      have hc : 2 * (j * dm) = 2 * j * dm := (Nat.mul_assoc _ _ _).symm
      omega
    have h1 : j * dm * (j * dm - w) + (2 * j * dm - w) * S_win + S_win * S_win =
        (j * dm + S_win) * (j * dm + S_win - w) := by
      have h2 : (j * dm + S_win) - w = (j * dm - w) + S_win := by omega
      rw [h2]
      have hjw : (j * dm - w) + w = j * dm := Nat.sub_add_cancel hwm
      have h2w : (2 * j * dm - w) + w = 2 * j * dm := Nat.sub_add_cancel h2dm
      grind
    omega
  have h1 : s' * (w * totalW) ≤ w * (j * (j - 1) * E_L) := by
    have ha1 := Nat.mul_le_mul_left w havg
    have hx : s' * (w * totalW) = w * (s' * totalW) := by grind
    omega
  have h2 : w * j * (j - 1) * E_L ≤ w * j * (j - 1) * (α * dm + β + α * δ_a) := by
    have hle : E_L ≤ α * dm + β + α * δ_a := by rw [hUa, Nat.mul_add] at hE1_fail; grind
    exact Nat.mul_le_mul_left _ hle
  have h3 := Nat.mul_le_mul_left s' htang
  have hx1 : w * (j * (j - 1) * E_L) = w * j * (j - 1) * E_L := by grind
  have hmul_E : s' * (j * dm * (j * dm - w) + (2 * j * dm - w) * S_win) ≤
      w * j * (j - 1) * (α * dm + β + α * δ_a) := by omega
  have hBtot_eq : B_tot + j * w * (j - 1) * (α * dm + β) = s' * j * dm * (j * dm - w) := by
    have hj_le := Nat.mul_le_mul_left j hBase_pos
    rw [hBtot_def, hBj_def, Nat.mul_sub_left_distrib]
    have ha : j * (w * (j - 1) * (α * dm + β)) = j * w * (j - 1) * (α * dm + β) := by grind
    have hb : j * (s' * dm * (j * dm - w)) = s' * j * dm * (j * dm - w) := by grind
    omega
  have hC_eq : C_co = w * j * (j - 1) * α := by rw [hCco_def, hCj_def]; grind
  have hA_eq : A * S_win = s' * (2 * j * dm - w) * S_win := by rw [hA_def]
  rw [Nat.mul_add] at hmul_E
  have hprod1 : s' * (j * dm * (j * dm - w)) = s' * j * dm * (j * dm - w) := by grind
  have hprod2 : s' * ((2 * j * dm - w) * S_win) = A * S_win := by
    rw [hA_def]; exact (Nat.mul_assoc s' (2 * j * dm - w) S_win).symm
  have hprod3 : w * j * (j - 1) * (α * dm + β + α * δ_a) =
      j * w * (j - 1) * (α * dm + β) + C_co * δ_a := by
    rw [hC_eq, Nat.mul_add]
    have hx : w * j * (j - 1) * (α * dm + β) = j * w * (j - 1) * (α * dm + β) := by grind
    have hy : w * j * (j - 1) * (α * δ_a) = w * j * (j - 1) * α * δ_a := by grind
    omega
  rw [hprod1, hprod2, hprod3, ← hBtot_eq] at hmul_E
  omega

private theorem pair_deg_ge_of_adj {p : Nat} (R : SimpleGraph p) (W : List (Fin p))
    (hWnd : W.Nodup) (x1 x2 : Fin p) (M dm : Nat)
    (hu1 : dm ≤ (W.filter fun y => !(R.adj x1 y)).length)
    (hbad2 : R.deg x2 ≤ M) :
    dm - M ≤ (W.filter fun y => !(R.adj x1 y) && !(R.adj x2 y)).length := by
  have h1 : (W.filter fun y => R.adj x2 y).length ≤ R.deg x2 :=
    length_le_of_nodup_subset _ _ (hWnd.filter _) (fun y hy =>
      List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)
  have hpart : (W.filter fun y => !(R.adj x1 y)).length ≤
      (W.filter fun y => !(R.adj x1 y) && !(R.adj x2 y)).length +
      (W.filter fun y => R.adj x2 y).length := by
    clear hu1 h1 hbad2 hWnd
    induction W with
    | nil => simp
    | cons y ys ih => cases ha : R.adj x1 y <;> cases hb : R.adj x2 y <;> simp [ha, hb] <;> omega
  omega

private theorem r1_eq_dm_sub_M (p M r' d0 dm : Nat)
    (h1 : d0 = r' - 1) (h2 : d0 = p - 3 * M) (h3 : dm = p - 2 * M) :
    r' - 1 = dm - M := by
  omega

private theorem d0_le_dm_sub_M (p M d0 dm : Nat)
    (h2 : d0 = p - 3 * M) (h3 : dm = p - 2 * M) :
    d0 ≤ dm - M := by
  omega

private theorem el_gt_branch1 (w j r' s' dm totalW E_L : Nat)
    (hj2 : 2 ≤ j) (hs'_pos : 0 < s') (hw_jdm : w < j * dm) (_hw_pos : 0 < w)
    (hB1 : w * (j - 1) * (r' - 1) + dm * w < j * dm * dm)
    (hcs : j * dm * (j * dm - w) ≤ w * totalW)
    (havg : s' * totalW ≤ j * (j - 1) * E_L) :
    s' * (r' - 1) < E_L := by
  have h1 : w * j * (j - 1) * (s' * (r' - 1)) < w * j * (j - 1) * E_L := by
    have hb1 : s' * j * (w * (j - 1) * (r' - 1)) < s' * j * (dm * (j * dm - w)) := by
      have hd_sub : dm * (j * dm - w) + dm * w = j * dm * dm := by
        rw [Nat.mul_sub_left_distrib]
        have hle : dm * w ≤ dm * (j * dm) := Nat.mul_le_mul_left dm (by omega)
        have hc : dm * (j * dm) = j * dm * dm := by grind
        omega
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hs'_pos (by omega))
    have h2 : s' * (j * dm * (j * dm - w)) ≤ s' * (w * totalW) := Nat.mul_le_mul_left s' hcs
    have h3 : w * (s' * totalW) ≤ w * (j * (j - 1) * E_L) := Nat.mul_le_mul_left w havg
    have ha1 : w * j * (j - 1) * (s' * (r' - 1)) = s' * j * (w * (j - 1) * (r' - 1)) := by grind
    have ha2 : s' * j * (dm * (j * dm - w)) = s' * (j * dm * (j * dm - w)) := by grind
    have ha3 : s' * (w * totalW) = w * (s' * totalW) := by grind
    have ha4 : w * (j * (j - 1) * E_L) = w * j * (j - 1) * E_L := by grind
    omega
  exact Nat.lt_of_mul_lt_mul_left h1

private theorem min_le_q_sub_j (M t mf q d j m_step : Nat)
    (h1 : mf + q = M) (h2 : j = t - mf) (h3 : d = q - j) (h4 : m_step = min (M - t) (j - 1))
    (hmf : mf < t - 1) (htM : t < M) :
    m_step ≤ d := by
  omega

private theorem pos_of_three_mul_pos (n : Nat) (h : 0 < 3 * n) : 0 < n := by
  omega

private theorem window_blowup_contradiction
    (δ : Nat → Nat) (d j m_step A B_tot C_co U_gap : Nat)
    (hm_d : m_step ≤ d) (hm_j : m_step ≤ j - 1) (hj2 : 2 ≤ j) (hm_pos : 1 ≤ m_step)
    (hstep_win : ∀ a ≤ d, A * ((List.range j).map fun i => δ (a + i)).sum + B_tot ≤ C_co * δ a)
    (hU_bd : ∀ i ≤ d + j - 1, δ i ≤ U_gap)
    (hBtot_pos : 0 < B_tot)
    (hAmp : 9 * C_co ≤ 5 * m_step * A) (hBase : C_co * U_gap < 3 * B_tot) :
    False := by
  by_cases hU0 : U_gap = 0
  · have h0 := hstep_win 0 (by omega)
    have hd0_le : δ 0 ≤ U_gap := hU_bd 0 (by omega)
    have hδ0 : δ 0 = 0 := by omega
    rw [hδ0, Nat.mul_zero] at h0; omega
  · by_cases hCA : C_co ≤ A
    · have hd := hstep_win d (Nat.le_refl d)
      have hδ_in_win : δ d ≤ ((List.range j).map fun i => δ (d + i)).sum := by
        have hj1 : j = (j - 1) + 1 := by omega
        rw [hj1, List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero]
        exact Nat.le_add_right _ _
      have h1 : A * δ d + B_tot ≤ A * ((List.range j).map fun i => δ (d + i)).sum + B_tot := by
        have := Nat.mul_le_mul_left A hδ_in_win; omega
      have h2 : C_co * δ d ≤ A * δ d := Nat.mul_le_mul_right (δ d) hCA
      omega
    · have hAC : A ≤ C_co := by omega
      have hblow := window_exp_blowup δ d j m_step A B_tot C_co U_gap hm_d hm_j hj2 hAC hstep_win hU_bd
      let X := C_co - A
      change C_co ^ m_step * B_tot ≤ X ^ (m_step + 1) * U_gap at hblow
      have hCXA : C_co = X + A := by dsimp only [X]; omega
      have h95 : 9 * (X + A) ≤ 5 * m_step * A := by rw [← hCXA]; exact hAmp
      have hamp2 := amp_deg2_of_9_5 X A m_step hm_pos h95
      rw [← hCXA] at hamp2
      have hX_pos : 0 < X := by dsimp only [X]; omega
      have hXU_lt : X * U_gap < 3 * B_tot := by
        have hle : X * U_gap ≤ C_co * U_gap := Nat.mul_le_mul_right U_gap (by omega)
        omega
      have hXpow_pos : 0 < X ^ m_step := Nat.pow_pos hX_pos
      have hcomb1 : 3 * X ^ m_step * B_tot ≤ C_co ^ m_step * B_tot := by
        have h := Nat.mul_le_mul_right B_tot hamp2
        rw [Nat.mul_assoc] at h ⊢; omega
      have hcomb2 : X ^ (m_step + 1) * U_gap < X ^ m_step * (3 * B_tot) := by
        have hp : X ^ (m_step + 1) * U_gap = X ^ m_step * (X * U_gap) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [hp]
        exact Nat.mul_lt_mul_of_pos_left hXU_lt hXpow_pos
      have hx3 : X ^ m_step * (3 * B_tot) = 3 * X ^ m_step * B_tot := by grind
      omega

private theorem embed_core_subcase_3_1 {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (I W I_free I_rem : List (Fin p))
    (hI : R.IsIndep I) (hp_pos : 0 < p) (hℓ_pos : 0 < ℓ) (hMlt : I.length < ℓ)
    (hW_nd : W.Nodup) (hW_nI : ∀ y ∈ W, y ∉ I) (hR_deg : ∀ x : Fin p, R.deg x ≤ I.length)
    (hS₂_nd : (coreS2 H).Nodup) (hV₃_nd : (coreV3 H).Nodup)
    (hts : (coreV3 H).length + (coreS2 H).length = ℓ) (htM : (coreV3 H).length < I.length)
    (hIfree_nd : I_free.Nodup) (hIrem_nd : I_rem.Nodup)
    (hI_split : I_free.length + I_rem.length = I.length)
    (hIfree_prop : ∀ x ∈ I_free, x ∈ I ∧ ℓ ≤ (W.filter fun y => !(R.adj x y)).length)
    (hIrem_prop : ∀ x ∈ I_rem, x ∈ I ∧ (W.filter fun y => !(R.adj x y)).length < ℓ)
    (h3_free : (coreV3 H).length - 1 ≤ I_free.length) :
    H.EmbedsInCompl R := by
  let S₂ := coreS2 H
  let V₃ := coreV3 H
  let s := S₂.length
  let t := V₃.length
  let dP : Fin p := ⟨0, hp_pos⟩
  let M := I.length
  let r := ℓ - M
  let m_f := I_free.length
  let q := I_rem.length
  let k_f := min t m_f
  have h3_free' : t - 1 ≤ m_f := h3_free
  have hkf_ge : t - 1 ≤ k_f := by dsimp only [k_f]; omega
  let H_free := V₃.take k_f
  let H_rem := V₃.drop k_f
  have hV3_app : H_free ++ H_rem = V₃ := List.take_append_drop k_f V₃
  have hV3_nd_app : (H_free ++ H_rem).Nodup := by rw [hV3_app]; exact hV₃_nd
  have hnd_sp := List.nodup_append.mp hV3_nd_app
  have hHfree_len : H_free.length = k_f := List.length_take_of_le (by omega)
  have hHrem_len : H_rem.length = t - k_f := List.length_drop
  have hHrem_le1 : H_rem.length ≤ 1 := by omega
  have hHrem_le_q : H_rem.length ≤ q := by
    have htM' : t < M := htM
    have hIs' : m_f + q = M := hI_split
    omega
  rcases fin_inject_of_card_le H_free I_free hnd_sp.1 hIfree_nd (by omega) with
    ⟨φ_free, hfree_len, hfree1, hfree2, hfree_mem, hfree_cov⟩
  rcases fin_inject_of_card_le H_rem I_rem hnd_sp.2.1 hIrem_nd hHrem_le_q with
    ⟨φ_rem, hrem_len, hrem1, hrem2, hrem_mem, hrem_cov⟩
  let φV3 := φ_free ++ φ_rem
  have hV3_len : φV3.length = V₃.length := by
    dsimp only [φV3]; rw [List.length_append, hfree_len, hrem_len, hHfree_len, hHrem_len]; omega
  have hV3_1 : (φV3.map Prod.fst).Nodup := by
    dsimp only [φV3]; rw [List.map_append, List.nodup_append]
    refine ⟨hfree1, hrem1, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
    exact hnd_sp.2.2 p1.1 (hfree_mem p1 hp1).1 p2.1 (hrem_mem p2 hp2).1 heq
  have hV3_2 : (φV3.map Prod.snd).Nodup := by
    dsimp only [φV3]; rw [List.map_append, List.nodup_append]
    refine ⟨hfree2, hrem2, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
    have h1 := (hIfree_prop p1.2 (hfree_mem p1 hp1).2).2
    have h2 := (hIrem_prop p2.2 (hrem_mem p2 hp2).2).2
    rw [heq] at h1; omega
  have hV3_mem : ∀ q ∈ φV3, q.1 ∈ V₃ ∧ q.2 ∈ I := fun q hq => by
    rcases List.mem_append.mp hq with h1 | h2
    · exact ⟨hV3_app ▸ List.mem_append_left _ (hfree_mem q h1).1, (hIfree_prop q.2 (hfree_mem q h1).2).1⟩
    · exact ⟨hV3_app ▸ List.mem_append_right _ (hrem_mem q h2).1, (hIrem_prop q.2 (hrem_mem q h2).2).1⟩
  let E : Fin ℓ → Fin p → Bool := fun u y =>
    !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
    !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
  have hdeg_ge : ∀ u ∈ S₂, r ≤ (W.filter fun y => E u y).length := by
    intro u hu
    have hnbr := s2Nbr_props H hmc hℓ_pos u hu
    have hfree_hit : s2Nbr1 H hℓ_pos u ∈ H_free ∨ s2Nbr2 H hℓ_pos u ∈ H_free := by
      have hn1 : s2Nbr1 H hℓ_pos u ∈ H_free ++ H_rem := hV3_app ▸ hnbr.2.2.2.1
      have hn2 : s2Nbr2 H hℓ_pos u ∈ H_free ++ H_rem := hV3_app ▸ hnbr.2.2.2.2.1
      rcases List.mem_append.mp hn1 with h1 | hr1
      · exact Or.inl h1
      · rcases List.mem_append.mp hn2 with h2 | hr2
        · exact Or.inr h2
        · exfalso
          have hnd2 : ([s2Nbr1 H hℓ_pos u, s2Nbr2 H hℓ_pos u] : List (Fin ℓ)).Nodup :=
            List.nodup_cons.mpr ⟨by simp [hnbr.2.2.1], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
          have hsub := length_le_of_nodup_subset _ H_rem hnd2
            (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
          simp only [List.length_cons, List.length_nil] at hsub
          omega
    have hbound_pair : ∀ (v_f v_o : Fin ℓ), v_f ∈ H_free → v_o ∈ V₃ →
        r ≤ (W.filter fun y => !(R.adj (lookupPair dP φV3 v_f) y) &&
          !(R.adj (lookupPair dP φV3 v_o) y)).length := by
      intro vf vo hvf hvo
      rcases hfree_cov vf hvf with ⟨qf, hqf, hqfeq⟩
      have hl_f : lookupPair dP φV3 vf = qf.2 := by
        rw [← hqfeq]; exact lookupPair_mem_snd dP φV3 hV3_1 qf (List.mem_append_left _ hqf)
      have hvo_cov : ∃ qo ∈ φV3, qo.1 = vo := by
        have hvo' : vo ∈ H_free ++ H_rem := hV3_app ▸ hvo
        rcases List.mem_append.mp hvo' with hvo1 | hvo2
        · rcases hfree_cov vo hvo1 with ⟨qo, hqo, hqoeq⟩; exact ⟨qo, List.mem_append_left _ hqo, hqoeq⟩
        · rcases hrem_cov vo hvo2 with ⟨qo, hqo, hqoeq⟩; exact ⟨qo, List.mem_append_right _ hqo, hqoeq⟩
      rcases hvo_cov with ⟨qo, hqo, hqoeq⟩
      have hl_o : lookupPair dP φV3 vo = qo.2 := by
        rw [← hqoeq]; exact lookupPair_mem_snd dP φV3 hV3_1 qo hqo
      have hufn_f : ℓ ≤ (W.filter fun y => !(R.adj qf.2 y)).length := (hIfree_prop _ (hfree_mem qf hqf).2).2
      have hbad_o : (W.filter fun y => R.adj qo.2 y).length ≤ M := hR_deg qo.2 |> fun h => Nat.le_trans
        (length_le_of_nodup_subset _ _ (hW_nd.filter _) (fun y hy =>
          List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)) h
      have hpart_aux : ∀ L : List (Fin p), (L.filter fun y => !(R.adj qf.2 y)).length ≤
          (L.filter fun y => !(R.adj qf.2 y) && !(R.adj qo.2 y)).length +
          (L.filter fun y => R.adj qo.2 y).length := by
        intro L
        induction L with
        | nil => simp
        | cons y ys ih =>
          cases ha : R.adj qf.2 y <;> cases hb : R.adj qo.2 y <;> simp [ha, hb] <;> omega
      have hpart_and := hpart_aux W
      rw [hl_f, hl_o]
      dsimp only [r]; omega
    rcases hfree_hit with h1 | h2
    · exact hbound_pair (s2Nbr1 H hℓ_pos u) (s2Nbr2 H hℓ_pos u) h1 hnbr.2.2.2.2.1
    · have h1' := hbound_pair (s2Nbr2 H hℓ_pos u) (s2Nbr1 H hℓ_pos u) h2 hnbr.2.2.2.1
      have hcongr : (W.filter fun y => !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y) &&
          !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y)).length = (W.filter fun y => E u y).length := by
        apply filter_length_congr W _ _ (fun y _ => by dsimp only [E]; exact Bool.and_comm _ _)
      omega
  have hr_le_s : r ≤ S₂.length := by
    dsimp only [r, M]; have : t + s = ℓ := hts; dsimp only [t, s] at *; omega
  rcases greedy_matching_of_deg_ge E r S₂ W hS₂_nd hW_nd hr_le_s hdeg_ge with
    ⟨Mat, hMat_len, hMat_1, hMat_2, hMat_mem⟩
  exact finish_embed_with_matching H R hmc I W hI hp_pos hMlt hW_nI
    φV3 hV3_len hV3_1 hV3_2 hV3_mem Mat hMat_len hMat_1 hMat_2
    (fun q hq => hMat_mem q hq)

theorem core_embeds_of_p_ge_11k {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (htf : R.IsTriangleFree) (hp : 11 * k ≤ p) :
    H.EmbedsInCompl R := by
  rcases R.exists_maxIndep with ⟨I, hI, hImax⟩
  by_cases hMge : ℓ ≤ I.length
  · exact embeds_of_indep_ge H R I hI hMge
  · have hMlt : I.length < ℓ := by omega
    by_cases hCase2 : 2 * I.length ≤ p - ℓ
    · exact embed_core_case2 H R hmc htf (by omega) I hI hImax hCase2
    · -- Case 3: `p - ℓ < 2 * M` and `M < ℓ`
      let S₂ := coreS2 H
      let V₃ := coreV3 H
      let s := S₂.length
      let t := V₃.length
      let Δ_t := coreDelta H
      let e₃ := coreE3 H
      rcases core_params H hmc with ⟨hS₂_nd, hV₃_nd, hts, ht2, ht_dt, _, hs_dt_e3, h5k⟩
      have hp_pos : 0 < p := by have := hmc.2.1; omega
      have hℓ_pos : 0 < ℓ := by have := hmc.1; omega
      let dP : Fin p := ⟨0, hp_pos⟩
      let dℓ : Fin ℓ := ⟨0, hℓ_pos⟩
      let M := I.length
      let r := ℓ - M
      let w := p - M
      let dm := p - 2 * M
      let d0 := if 3 * M ≤ p then p - 3 * M else 0
      have h2M_gt : p - ℓ < 2 * M := by dsimp only [M]; omega
      have hr_pos : 1 ≤ r := by dsimp only [r, M]; omega
      have htM : t < M := by dsimp only [M, t, V₃]; omega
      have hW_nd : ((List.finRange p).filter fun y => !(y ∈ I)).Nodup := (List.nodup_finRange p).filter _
      let W := (List.finRange p).filter fun y => !(y ∈ I)
      have hW_len : W.length = w := by
        have hpart := filter_add_filter_not (List.finRange p) (fun y => decide (y ∈ I))
        have h1 : ((List.finRange p).filter fun y => decide (y ∈ I)).length = M := by
          have ha : ((List.finRange p).filter fun y => decide (y ∈ I)).length ≤ I.length :=
            length_le_of_nodup_subset _ _ ((List.nodup_finRange p).filter _) (fun y hy => by
              simp only [List.mem_filter, decide_eq_true_eq] at hy; exact hy.2)
          have hb : I.length ≤ ((List.finRange p).filter fun y => decide (y ∈ I)).length :=
            length_le_of_nodup_subset _ _ hI.1 (fun y hy => List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hy]⟩)
          omega
        have h2 : W.length = ((List.finRange p).filter fun y => !(decide (y ∈ I))).length :=
          filter_length_congr _ _ _ (fun y _ => by simp)
        rw [List.length_finRange] at hpart
        dsimp only [M, w]; omega
      have hW_nI : ∀ y ∈ W, y ∉ I := fun y hy => by
        simp only [W, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
        exact hy.2
      have hR_deg : ∀ x : Fin p, R.deg x ≤ M := fun x => hImax _ (R.deg_le_indep_of_triangleFree htf x)
      let ufn : Fin p → Nat := fun x => (W.filter fun y => !(R.adj x y)).length
      have hufn_ge : ∀ x : Fin p, dm ≤ ufn x := fun x => by
        have hpart := filter_add_filter_not W (fun y => R.adj x y)
        have hbad : (W.filter fun y => R.adj x y).length ≤ R.deg x :=
          length_le_of_nodup_subset _ _ (hW_nd.filter _) (fun y hy =>
            List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)
        have := hR_deg x
        dsimp only [ufn, dm]; omega
      have hW_bad_exact : ∀ x ∈ I, (W.filter fun y => R.adj x y).length = R.deg x := fun x hxI => by
        have h1 : (W.filter fun y => R.adj x y).length ≤ R.deg x :=
          length_le_of_nodup_subset _ _ (hW_nd.filter _) (fun y hy =>
            List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)
        have h2 : R.deg x ≤ (W.filter fun y => R.adj x y).length :=
          length_le_of_nodup_subset _ _ ((List.nodup_finRange p).filter _) (fun y hy => by
            have hy' := List.mem_filter.mp hy
            have hynI : y ∉ I := fun hyI => by
              have hbad := hI.2 x hxI y hyI
              rw [hbad] at hy'; cases hy'.2
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hynI]⟩, hy'.2⟩)
        omega
      let I_free := I.filter fun x => decide (ℓ ≤ ufn x)
      let I_rem := I.filter fun x => !(decide (ℓ ≤ ufn x))
      have hIfree_nd : I_free.Nodup := hI.1.filter _
      have hIrem_nd : I_rem.Nodup := hI.1.filter _
      have hI_split : I_free.length + I_rem.length = M := by
        have hpart := filter_add_filter_not I (fun x => decide (ℓ ≤ ufn x))
        dsimp only [I_free, I_rem, M]; exact hpart
      have hIfree_prop : ∀ x ∈ I_free, x ∈ I ∧ ℓ ≤ ufn x := fun x hx => by
        simp only [I_free, List.mem_filter, decide_eq_true_eq] at hx; exact hx
      have hIrem_prop : ∀ x ∈ I_rem, x ∈ I ∧ ufn x < ℓ := fun x hx => by
        simp only [I_rem, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at hx; exact hx
      let m_f := I_free.length
      let q := I_rem.length
      -- Helper lemma: whenever `(H_free ++ H_rem)` covers `V₃` with `H_free → I_free` and `H_rem → I_rem`,
      -- every `u ∈ S₂` with a neighbor in `H_free` has `W`-degree `≥ r`!
      by_cases h3_free : t - 1 ≤ m_f
      · exact embed_core_subcase_3_1 H R hmc I W I_free I_rem hI hp_pos hℓ_pos hMlt hW_nd hW_nI hR_deg
          hS₂_nd hV₃_nd hts htM hIfree_nd hIrem_nd hI_split hIfree_prop hIrem_prop h3_free
      · -- Subcase 3.2: `m_f ≤ t - 2`, so `j := t - m_f ≥ 2`
        have hm_f_lt : m_f < t - 1 := by omega
        let j := t - m_f
        have hj2 : 2 ≤ j := by dsimp only [j]; omega
        have hjt : j ≤ t := by dsimp only [j]; omega
        let dS2 : Fin ℓ → Nat := fun v => (S₂.filter fun u => H.adj u v).length
        let V₃_s := sortDesc dS2 V₃
        have hV3s_nd : V₃_s.Nodup := nodup_sortDesc dS2 hV₃_nd
        have hV3s_len : V₃_s.length = t := length_sortDesc dS2 V₃
        let H_free := V₃_s.take m_f
        let H_rem := V₃_s.drop m_f
        have hH_app : H_free ++ H_rem = V₃_s := List.take_append_drop m_f V₃_s
        have hnd_sp := List.nodup_append.mp (hH_app.symm ▸ hV3s_nd)
        have hHfree_nd : H_free.Nodup := hnd_sp.1
        have hHrem_nd : H_rem.Nodup := hnd_sp.2.1
        have hH_disj : ∀ a ∈ H_free, ∀ b ∈ H_rem, a ≠ b := hnd_sp.2.2
        have hHfree_len : H_free.length = m_f := List.length_take_of_le (by omega)
        have hHrem_len : H_rem.length = j := by dsimp only [H_rem, j]; rw [List.length_drop, hV3s_len]
        have hHfree_sub : ∀ v ∈ H_free, v ∈ V₃ := fun v hv => by
          have : v ∈ V₃_s := by rw [← hH_app]; exact List.mem_append_left _ hv
          exact (mem_sortDesc dS2 v V₃).mp this
        have hHrem_sub : ∀ v ∈ H_rem, v ∈ V₃ := fun v hv => by
          have : v ∈ V₃_s := by rw [← hH_app]; exact List.mem_append_right _ hv
          exact (mem_sortDesc dS2 v V₃).mp this
        let S_in := S₂.filter fun u =>
          decide (s2Nbr1 H hℓ_pos u ∈ H_rem) && decide (s2Nbr2 H hℓ_pos u ∈ H_rem)
        let S_touch := S₂.filter fun u =>
          !(decide (s2Nbr1 H hℓ_pos u ∈ H_rem) && decide (s2Nbr2 H hℓ_pos u ∈ H_rem))
        have hSin_nd : S_in.Nodup := hS₂_nd.filter _
        have hStouch_nd : S_touch.Nodup := hS₂_nd.filter _
        have hS_split : S_in.length + S_touch.length = s :=
          filter_add_filter_not S₂ _
        let st := S_touch.length
        let s' := S_in.length
        have hStouch_in_free : ∀ u ∈ S_touch, s2Nbr1 H hℓ_pos u ∈ H_free ∨ s2Nbr2 H hℓ_pos u ∈ H_free := by
          intro u hu
          have hu' := List.mem_filter.mp hu
          have hnbr := s2Nbr_props H hmc hℓ_pos u hu'.1
          have hn1 : s2Nbr1 H hℓ_pos u ∈ H_free ++ H_rem := hH_app ▸ ((mem_sortDesc dS2 _ V₃).mpr hnbr.2.2.2.1)
          have hn2 : s2Nbr2 H hℓ_pos u ∈ H_free ++ H_rem := hH_app ▸ ((mem_sortDesc dS2 _ V₃).mpr hnbr.2.2.2.2.1)
          have hnot := hu'.2
          rcases List.mem_append.mp hn1 with h1 | hr1
          · exact Or.inl h1
          · rcases List.mem_append.mp hn2 with h2 | hr2
            · exact Or.inr h2
            · exfalso; simp [hr1, hr2] at hnot
        have h_tst : s * (t - j) ≤ t * st := by
          have htmf : t - j = m_f := by dsimp only [j]; omega
          rw [htmf]
          have htop := sum_take_sortDesc_ge dS2 V₃ m_f (by omega)
          have hV3_sum : (V₃.map dS2).sum = 2 * s := by
            calc (V₃.map dS2).sum
                = (V₃.map fun v => (S₂.map fun u => if H.adj u v then 1 else 0).sum).sum := by
                  congr 1; apply List.map_congr_left; intro v _; exact filter_length_eq_sum_ite _ _
              _ = (S₂.map fun u => (V₃.map fun v => if H.adj u v then 1 else 0).sum).sum :=
                  sum_sum_swap V₃ S₂ _
              _ = (S₂.map fun _ => 2).sum := by
                  congr 1; apply List.map_congr_left; intro u hu
                  have hnbr := s2Nbr_props H hmc hℓ_pos u hu
                  have h1 : (V₃.map fun v => if H.adj u v then 1 else 0).sum =
                      (V₃.filter fun v => H.adj u v).length := (filter_length_eq_sum_ite _ _).symm
                  rw [h1]
                  have ha : (V₃.filter fun v => H.adj u v).length ≤ H.deg u :=
                    length_le_of_nodup_subset _ _ (hV₃_nd.filter _) (fun v hv =>
                      List.mem_filter.mpr ⟨List.mem_finRange v, (List.mem_filter.mp hv).2⟩)
                  have hb : 2 ≤ (V₃.filter fun v => H.adj u v).length := by
                    have hnd2 : ([s2Nbr1 H hℓ_pos u, s2Nbr2 H hℓ_pos u] : List (Fin ℓ)).Nodup :=
                      List.nodup_cons.mpr ⟨by simp [hnbr.2.2.1], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
                    have hsub := length_le_of_nodup_subset _ (V₃.filter fun v => H.adj u v) hnd2 (fun z hz => by
                      simp at hz; rcases hz with rfl | rfl
                      · exact List.mem_filter.mpr ⟨hnbr.2.2.2.1, hnbr.1⟩
                      · exact List.mem_filter.mpr ⟨hnbr.2.2.2.2.1, hnbr.2.1⟩)
                    simpa using hsub
                  have hdu : H.deg u = 2 := by
                    simp only [S₂, coreS2, List.mem_filter, decide_eq_true_eq] at hu; exact hu.2
                  omega
              _ = 2 * s := by rw [sum_map_const]; omega
          have hHfree_sum : (H_free.map dS2).sum ≤ 2 * st := by
            calc (H_free.map dS2).sum
                = (H_free.map fun v => (S₂.map fun u => if H.adj u v then 1 else 0).sum).sum := by
                  congr 1; apply List.map_congr_left; intro v _; exact filter_length_eq_sum_ite _ _
              _ = (S₂.map fun u => (H_free.map fun v => if H.adj u v then 1 else 0).sum).sum :=
                  sum_sum_swap H_free S₂ _
              _ = (S₂.map fun u => (H_free.filter fun v => H.adj u v).length).sum := by
                  congr 1; apply List.map_congr_left; intro u _; exact (filter_length_eq_sum_ite _ _).symm
              _ = (S_in.map fun u => (H_free.filter fun v => H.adj u v).length).sum +
                  (S_touch.map fun u => (H_free.filter fun v => H.adj u v).length).sum := by
                  exact (filter_sum_partition S₂ _ _).symm
              _ ≤ 2 * st := by
                  have h0 : (S_in.map fun u => (H_free.filter fun v => H.adj u v).length).sum = 0 := by
                    have hz : ∀ u ∈ S_in, (H_free.filter fun v => H.adj u v).length = 0 := by
                      intro u hu
                      have hu' := List.mem_filter.mp hu
                      have hnbr := s2Nbr_props H hmc hℓ_pos u hu'.1
                      have hboth : s2Nbr1 H hℓ_pos u ∈ H_rem ∧ s2Nbr2 H hℓ_pos u ∈ H_rem := by
                        have := hu'.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
                      by_cases hnil : H_free.filter (fun v => H.adj u v) = []
                      · simp [hnil]
                      · exfalso
                        rcases List.exists_mem_of_ne_nil _ hnil with ⟨v, hv⟩
                        have hv' := List.mem_filter.mp hv
                        rcases hnbr.2.2.2.2.2 v hv'.2 with rfl | rfl
                        · exact hH_disj _ hv'.1 _ hboth.1 rfl
                        · exact hH_disj _ hv'.1 _ hboth.2 rfl
                    calc (S_in.map fun u => (H_free.filter fun v => H.adj u v).length).sum
                        = (S_in.map fun _ => 0).sum := by
                          congr 1; apply List.map_congr_left; exact hz
                      _ = 0 := by rw [sum_map_const]; simp
                  have h2 : (S_touch.map fun u => (H_free.filter fun v => H.adj u v).length).sum ≤ 2 * st := by
                    calc (S_touch.map fun u => (H_free.filter fun v => H.adj u v).length).sum
                        ≤ S_touch.length * 2 := by
                          apply sum_map_le_const; intro u hu
                          have huS2 := (List.mem_filter.mp hu).1
                          have hdu : H.deg u = 2 := by
                            simp only [S₂, coreS2, List.mem_filter, decide_eq_true_eq] at huS2; exact huS2.2
                          have hle := length_le_of_nodup_subset _ ((List.finRange ℓ).filter fun v => H.adj u v)
                            (hHfree_nd.filter _) (fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, (List.mem_filter.mp hv).2⟩)
                          change (H_free.filter fun v => H.adj u v).length ≤ H.deg u at hle
                          omega
                      _ = 2 * st := by dsimp only [st]; omega
                  omega
          rw [hV3_sum] at htop
          have hH_le : t * (H_free.map dS2).sum ≤ t * (2 * st) := Nat.mul_le_mul_left t hHfree_sum
          change m_f * (2 * s) ≤ t * (H_free.map dS2).sum at htop
          have h1 : m_f * (2 * s) ≤ t * (2 * st) := Nat.le_trans htop hH_le
          have ha : m_f * (2 * s) = 2 * (m_f * s) := by grind
          have hb : t * (2 * st) = 2 * (t * st) := by grind
          have h2 : m_f * s ≤ t * st := by omega
          rw [Nat.mul_comm] at h2
          exact h2
        -- Common helper: given ANY injection `φ_free : H_free → I_free` and `φ_rem : H_rem → I_rem`,
        -- combine into `φV3` covering `V₃ → I`, and prove every `u ∈ S_touch` has `W`-deg `≥ r`.
        have hCombine_φ : ∀ (φ_free φ_rem : List (Fin ℓ × Fin p)),
            φ_free.length = H_free.length → (φ_free.map Prod.fst).Nodup → (φ_free.map Prod.snd).Nodup →
            (∀ q ∈ φ_free, q.1 ∈ H_free ∧ q.2 ∈ I_free) →
            φ_rem.length = H_rem.length → (φ_rem.map Prod.fst).Nodup → (φ_rem.map Prod.snd).Nodup →
            (∀ q ∈ φ_rem, q.1 ∈ H_rem ∧ q.2 ∈ I_rem) →
            let φV3 := φ_free ++ φ_rem
            φV3.length = V₃.length ∧ (φV3.map Prod.fst).Nodup ∧ (φV3.map Prod.snd).Nodup ∧
            (∀ q ∈ φV3, q.1 ∈ V₃ ∧ q.2 ∈ I) ∧
            (∀ u ∈ S_touch, r ≤ (W.filter fun y =>
              !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
              !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)).length) := by
          intro φ_free φ_rem hf_l hf1 hf2 hf_m hr_l hr1 hr2 hr_m φV3
          have hV3_l : φV3.length = V₃.length := by
            dsimp only [φV3]; rw [List.length_append, hf_l, hr_l, hHfree_len, hHrem_len]; dsimp only [j]; omega
          have hV3_1' : (φV3.map Prod.fst).Nodup := by
            dsimp only [φV3]; rw [List.map_append, List.nodup_append]
            refine ⟨hf1, hr1, fun a ha b hb heq => ?_⟩
            rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
            rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
            exact hH_disj p1.1 (hf_m p1 hp1).1 p2.1 (hr_m p2 hp2).1 heq
          have hV3_2' : (φV3.map Prod.snd).Nodup := by
            dsimp only [φV3]; rw [List.map_append, List.nodup_append]
            refine ⟨hf2, hr2, fun a ha b hb heq => ?_⟩
            rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
            rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
            have h1 := (hIfree_prop p1.2 (hf_m p1 hp1).2).2
            have h2 := (hIrem_prop p2.2 (hr_m p2 hp2).2).2
            rw [heq] at h1; omega
          have hV3_m' : ∀ q ∈ φV3, q.1 ∈ V₃ ∧ q.2 ∈ I := fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · exact ⟨hHfree_sub q.1 (hf_m q h1).1, (hIfree_prop q.2 (hf_m q h1).2).1⟩
            · exact ⟨hHrem_sub q.1 (hr_m q h2).1, (hIrem_prop q.2 (hr_m q h2).2).1⟩
          have hHfree_cov : ∀ v ∈ H_free, ∃ q ∈ φ_free, q.1 = v := fun v hv => by
            apply Classical.byContradiction; intro hno
            have hsub := length_le_of_nodup_subset (φ_free.map Prod.fst) (H_free.erase v) hf1 (fun x hx => by
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
              exact mem_erase_of_ne (hf_m q hq).1 (fun heq => hno ⟨q, hq, heq⟩))
            have her := length_erase_of_mem hv
            have hml : (φ_free.map Prod.fst).length = φ_free.length := by simp
            omega
          have hV3_cov' : ∀ v ∈ V₃, ∃ q ∈ φV3, q.1 = v := fun v hv => by
            apply Classical.byContradiction; intro hno
            have hsub := length_le_of_nodup_subset (φV3.map Prod.fst) (V₃.erase v) hV3_1' (fun x hx => by
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
              exact mem_erase_of_ne (hV3_m' q hq).1 (fun heq => hno ⟨q, hq, heq⟩))
            have her := length_erase_of_mem hv
            have hml : (φV3.map Prod.fst).length = φV3.length := by simp
            omega
          have hTdeg : ∀ u ∈ S_touch, r ≤ (W.filter fun y =>
              !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
              !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)).length := by
            intro u hu
            have hnbr := s2Nbr_props H hmc hℓ_pos u (List.mem_filter.mp hu).1
            have hbound_pair : ∀ (v_f v_o : Fin ℓ), v_f ∈ H_free → v_o ∈ V₃ →
                r ≤ (W.filter fun y => !(R.adj (lookupPair dP φV3 v_f) y) &&
                  !(R.adj (lookupPair dP φV3 v_o) y)).length := by
              intro vf vo hvf hvo
              rcases hHfree_cov vf hvf with ⟨qf, hqf, hqfeq⟩
              rcases hV3_cov' vo hvo with ⟨qo, hqo, hqoeq⟩
              have hl_f : lookupPair dP φV3 vf = qf.2 := by
                rw [← hqfeq]; exact lookupPair_mem_snd dP φV3 hV3_1' qf (List.mem_append_left _ hqf)
              have hl_o : lookupPair dP φV3 vo = qo.2 := by
                rw [← hqoeq]; exact lookupPair_mem_snd dP φV3 hV3_1' qo hqo
              have hufn_f : ℓ ≤ ufn qf.2 := (hIfree_prop _ (hf_m qf hqf).2).2
              have hbad_o : (W.filter fun y => R.adj qo.2 y).length ≤ M := Nat.le_trans
                (length_le_of_nodup_subset _ _ (hW_nd.filter _) (fun y hy =>
                  List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)) (hR_deg qo.2)
              have hpart_and : (W.filter fun y => !(R.adj qf.2 y)).length ≤
                  (W.filter fun y => !(R.adj qf.2 y) && !(R.adj qo.2 y)).length +
                  (W.filter fun y => R.adj qo.2 y).length := by
                clear hufn_f hbad_o hl_f hl_o hqf hvf hvo
                induction W with
                | nil => simp
                | cons y ys ih =>
                  cases ha : R.adj qf.2 y <;> cases hb : R.adj qo.2 y <;> simp [ha, hb] <;> omega
              rw [hl_f, hl_o]
              dsimp only [ufn] at hufn_f; dsimp only [r]; omega
            rcases hStouch_in_free u hu with h1 | h2
            · exact hbound_pair (s2Nbr1 H hℓ_pos u) (s2Nbr2 H hℓ_pos u) h1 hnbr.2.2.2.2.1
            · have h1' := hbound_pair (s2Nbr2 H hℓ_pos u) (s2Nbr1 H hℓ_pos u) h2 hnbr.2.2.2.1
              have hcongr : (W.filter fun y => !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y) &&
                  !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y)).length =
                  (W.filter fun y => !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
                  !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)).length := by
                apply filter_length_congr W _ _ (fun y _ => Bool.and_comm _ _)
              omega
          exact ⟨hV3_l, hV3_1', hV3_2', hV3_m', hTdeg⟩
        rcases fin_inject_of_card_le H_free I_free hHfree_nd hIfree_nd (by omega) with
          ⟨φ_free, hf_l, hf1, hf2, hf_m, _⟩
        by_cases hr_st : r ≤ st
        · -- Subcase 3.2a: `r ≤ st`, greedy matching on `S_touch` finishes directly!
          rcases fin_inject_of_card_le H_rem I_rem hHrem_nd hIrem_nd (by omega) with
            ⟨φ_rem, hr_l, hr1, hr2, hr_m, _⟩
          rcases hCombine_φ φ_free φ_rem hf_l hf1 hf2 hf_m hr_l hr1 hr2 hr_m with
            ⟨hV3_l, hV3_1', hV3_2', hV3_m', hTdeg⟩
          let φV3 := φ_free ++ φ_rem
          let E : Fin ℓ → Fin p → Bool := fun u y =>
            !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
            !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
          rcases greedy_matching_of_deg_ge E r S_touch W hStouch_nd hW_nd hr_st hTdeg with
            ⟨Mat, hMat_len, hMat_1, hMat_2, hMat_mem⟩
          exact finish_embed_with_matching H R hmc I W hI hp_pos hMlt hW_nI
            φV3 hV3_l hV3_1' hV3_2' hV3_m' Mat hMat_len hMat_1 hMat_2
            (fun q hq => ⟨(List.mem_filter.mp (hMat_mem q hq).1).1, (hMat_mem q hq).2.1, (hMat_mem q hq).2.2⟩)
        · -- Subcase 3.2b: `st < r`, let `r' := r - st ≥ 1`
          have hst_lt : st < r := by omega
          rcases case3_11k_bounds k p Δ_t e₃ t s ℓ M w dm d0 r st j hmc.2.1 hp ht_dt ht2
              hs_dt_e3 hts.symm h2M_gt hMlt rfl rfl rfl rfl hst_lt h_tst hj2 hjt with
            ⟨htM', hrs', hdm_ℓ, hm_pos, hw_q1, hcore_b⟩
          let r' := r - st
          have hr'_ge1 : 1 ≤ r' := by dsimp only [r']; omega
          have hr'_le_s' : r' ≤ s' := by dsimp only [r', s', st]; omega
          have hr'_add : r' + st = r := by dsimp only [r']; omega
          -- Helper to extend any size-`r'` matching `M_in` of `S_in` into `W` via `extend_matching_greedy_last`
          have hFinish_Min : ∀ (φ_rem Mat_in : List (Fin ℓ × Fin p)),
              φ_rem.length = H_rem.length → (φ_rem.map Prod.fst).Nodup → (φ_rem.map Prod.snd).Nodup →
              (∀ q ∈ φ_rem, q.1 ∈ H_rem ∧ q.2 ∈ I_rem) →
              Mat_in.length = r' → (Mat_in.map Prod.fst).Nodup → (Mat_in.map Prod.snd).Nodup →
              (∀ q ∈ Mat_in, q.1 ∈ S_in ∧ q.2 ∈ W ∧
                !(R.adj (lookupPair dP (φ_free ++ φ_rem) (s2Nbr1 H hℓ_pos q.1)) q.2) &&
                !(R.adj (lookupPair dP (φ_free ++ φ_rem) (s2Nbr2 H hℓ_pos q.1)) q.2) = true) →
              H.EmbedsInCompl R := by
            intro φ_rem Mat_in hr_l hr1 hr2 hr_m hMin_l hMin_1 hMin_2 hMin_prop
            rcases hCombine_φ φ_free φ_rem hf_l hf1 hf2 hf_m hr_l hr1 hr2 hr_m with
              ⟨hV3_l, hV3_1', hV3_2', hV3_m', hTdeg⟩
            let φV3 := φ_free ++ φ_rem
            let E : Fin ℓ → Fin p → Bool := fun u y =>
              !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
              !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
            have hdisj_st : ∀ u ∈ S_touch, u ∉ Mat_in.map Prod.fst := fun u hu hm => by
              rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
              have hq1 := (List.mem_filter.mp (hMin_prop q hq).1).2
              have hu1 := (List.mem_filter.mp hu).2
              simp only [Bool.not_eq_true'] at hu1
              rw [hq1] at hu1; cases hu1
            have hTdeg' : ∀ u ∈ S_touch, Mat_in.length + S_touch.length ≤ (W.filter fun y => E u y).length := by
              intro u hu; rw [hMin_l]; change r' + st ≤ _; rw [hr'_add]; exact hTdeg u hu
            rcases extend_matching_greedy_last E S_touch W Mat_in hMin_1 hMin_2 hStouch_nd hW_nd
                hdisj_st hTdeg' (fun q hq => (hMin_prop q hq).2.1) with
              ⟨Mat, hMat_l, hMat_1, hMat_2, hMat_p⟩
            refine finish_embed_with_matching H R hmc I W hI hp_pos hMlt hW_nI
              φV3 hV3_l hV3_1' hV3_2' hV3_m' Mat (by rw [hMat_l, hMin_l]; exact hr'_add) hMat_1 hMat_2 ?_
            intro q hq
            rcases hMat_p q hq with h1 | ⟨h1, h2, h3⟩
            · have hm := hMin_prop q h1
              exact ⟨(List.mem_filter.mp hm.1).1, hm.2.1, hm.2.2⟩
            · exact ⟨(List.mem_filter.mp h1).1, h2, h3⟩
          by_cases hr'_le_d0 : r' ≤ d0
          · -- Sub-subcase `r' ≤ d0` (includes `r' = 1` whenever `1 ≤ d0`!)
            have h3M : 3 * M ≤ p := by dsimp only [d0] at hr'_le_d0; split at hr'_le_d0 <;> omega
            have hd0_eq : d0 = p - 3 * M := by dsimp only [d0]; simp [h3M]
            rcases fin_inject_of_card_le H_rem I_rem hHrem_nd hIrem_nd (by omega) with
              ⟨φ_rem, hr_l, hr1, hr2, hr_m, hr_cov⟩
            let φV3 := φ_free ++ φ_rem
            let E : Fin ℓ → Fin p → Bool := fun u y =>
              !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
              !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
            have hdeg_ge : ∀ u ∈ S_in, r' ≤ (W.filter fun y => E u y).length := by
              intro u hu
              have hu' := List.mem_filter.mp hu
              have hboth := hu'.2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
              rcases hr_cov _ hboth.1 with ⟨q1, hq1, hq1eq⟩
              rcases hr_cov _ hboth.2 with ⟨q2, hq2, hq2eq⟩
              have hV3_1'' : (φV3.map Prod.fst).Nodup :=
                (hCombine_φ φ_free φ_rem hf_l hf1 hf2 hf_m hr_l hr1 hr2 hr_m).2.1
              have hl1 : lookupPair dP φV3 (s2Nbr1 H hℓ_pos u) = q1.2 := by
                rw [← hq1eq]; exact lookupPair_mem_snd dP φV3 hV3_1'' q1 (List.mem_append_right _ hq1)
              have hl2 : lookupPair dP φV3 (s2Nbr2 H hℓ_pos u) = q2.2 := by
                rw [← hq2eq]; exact lookupPair_mem_snd dP φV3 hV3_1'' q2 (List.mem_append_right _ hq2)
              have hu1 := hufn_ge q1.2
              have hbad2 : (W.filter fun y => R.adj q2.2 y).length ≤ M := Nat.le_trans
                (length_le_of_nodup_subset _ _ (hW_nd.filter _) (fun y hy =>
                  List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)) (hR_deg q2.2)
              have hpart_and : (W.filter fun y => !(R.adj q1.2 y)).length ≤
                  (W.filter fun y => !(R.adj q1.2 y) && !(R.adj q2.2 y)).length +
                  (W.filter fun y => R.adj q2.2 y).length := by
                clear hu1 hbad2 hl1 hl2 hq1 hq2
                induction W with
                | nil => simp
                | cons y ys ih => cases ha : R.adj q1.2 y <;> cases hb : R.adj q2.2 y <;> simp [ha, hb] <;> omega
              dsimp only [E]; rw [hl1, hl2]
              dsimp only [ufn] at hu1; omega
            rcases greedy_matching_of_deg_ge E r' S_in W hSin_nd hW_nd hr'_le_s' hdeg_ge with
              ⟨Mat_in, hMin_l, hMin_1, hMin_2, hMin_mem⟩
            exact hFinish_Min φ_rem Mat_in hr_l hr1 hr2 hr_m hMin_l hMin_1 hMin_2 hMin_mem
          · have hd0_lt_r' : d0 < r' := by omega
            let wfn : Fin p → Fin p → Nat := fun a b =>
              (W.filter fun y => !(R.adj a y) && !(R.adj b y)).length
            let S_pairs := S_in.map fun u => (posIn H_rem (s2Nbr1 H hℓ_pos u), posIn H_rem (s2Nbr2 H hℓ_pos u))
            have hSpairs_len : S_pairs.length = s' := by simp [S_pairs, s']
            have hSpairs_in : ∀ pr ∈ S_pairs, pr.1 < j ∧ pr.2 < j ∧ pr.1 ≠ pr.2 := by
              intro pr hpr
              rcases List.mem_map.mp hpr with ⟨u, hu, rfl⟩
              have hu' := List.mem_filter.mp hu
              have hboth : s2Nbr1 H hℓ_pos u ∈ H_rem ∧ s2Nbr2 H hℓ_pos u ∈ H_rem := by
                have := hu'.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
              have hnbr := s2Nbr_props H hmc hℓ_pos u hu'.1
              have hlt1 : posIn H_rem (s2Nbr1 H hℓ_pos u) < j := by rw [← hHrem_len]; exact posIn_lt H_rem _ hboth.1
              have hlt2 : posIn H_rem (s2Nbr2 H hℓ_pos u) < j := by rw [← hHrem_len]; exact posIn_lt H_rem _ hboth.2
              have hne : posIn H_rem (s2Nbr1 H hℓ_pos u) ≠ posIn H_rem (s2Nbr2 H hℓ_pos u) := fun heq => by
                have h1 := listAt_posIn dℓ H_rem _ hboth.1
                have h2 := listAt_posIn dℓ H_rem _ hboth.2
                rw [heq] at h1; exact hnbr.2.2.1 (h1.symm.trans h2)
              exact ⟨hlt1, hlt2, hne⟩
            by_cases hr'_eq1 : r' = 1
            · -- Sub-subcase `r' = 1`: `w < q * dm` gives `0 < E_L` on `I_rem`!
              have hq_ge : M - t + 2 ≤ q := by dsimp only [q]; omega
              have hwm : w < q * dm := Nat.lt_of_lt_of_le hw_q1 (Nat.mul_le_mul_right dm hq_ge)
              have hcs := cauchy_schwarz_wfn_total R W I_rem hIrem_nd dm (by omega : W.length ≤ q * dm)
                (fun a _ => hufn_ge a)
              dsimp only at hcs
              have htot_pos : 0 < (I_rem.map fun a => ((I_rem.erase a).map fun b => wfn a b).sum).sum := by
                rw [hW_len] at hcs
                change q * dm * (q * dm - w) ≤ w * (I_rem.map fun a => ((I_rem.erase a).map fun b => wfn a b).sum).sum at hcs
                have hpos : 0 < q * dm * (q * dm - w) :=
                  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
                by_cases h0 : (I_rem.map fun a => ((I_rem.erase a).map fun b => wfn a b).sum).sum = 0
                · rw [h0, Nat.mul_zero] at hcs; omega
                · exact Nat.pos_of_ne_zero h0
              rcases exists_kTuple_pair_sum_ge j q hj2 (by omega) I_rem hIrem_nd rfl
                  S_pairs hSpairs_in wfn dP with ⟨L, hL_mem, hL_avg⟩
              have hL_props := mem_kTuples_props j I_rem hIrem_nd L hL_mem
              have hEL_pos : 0 < (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum := by
                rw [hSpairs_len] at hL_avg
                change s' * _ ≤ q * (q - 1) * (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum at hL_avg
                have hs'_pos : 1 ≤ s' := by dsimp only [s'] at hr'_le_s' ⊢; omega
                have h1 : 0 < s' * (I_rem.map fun a => ((I_rem.erase a).map fun b => wfn a b).sum).sum :=
                  Nat.mul_pos hs'_pos htot_pos
                by_cases h0 : (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum = 0
                · rw [h0, Nat.mul_zero] at hL_avg; omega
                · exact Nat.pos_of_ne_zero h0
              have hpair_pos : ∃ u ∈ S_in, 1 ≤ wfn (L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP)
                  (L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP) := by
                apply Classical.byContradiction; intro hno
                have hz : (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum = 0 := by
                  dsimp only [S_pairs]; rw [List.map_map]
                  have hm0 : (S_in.map ((fun pr : Nat × Nat => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)) ∘
                      fun u => (posIn H_rem (s2Nbr1 H hℓ_pos u), posIn H_rem (s2Nbr2 H hℓ_pos u)))) =
                      S_in.map (fun _ => 0) := by
                    apply List.map_congr_left; intro u hu
                    have := not_exists.mp hno u
                    have hle0 : ¬(1 ≤ wfn (L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP)
                        (L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP)) := fun h => this ⟨hu, h⟩
                    simp only [Function.comp]; omega
                  rw [hm0, sum_map_const]; simp
                omega
              rcases hpair_pos with ⟨u₀, hu₀, hu₀_pos⟩
              rcases tuple_pairs_props H_rem I_rem L dℓ dP hHrem_nd hHrem_len hL_props.1 hL_props.2.1 hL_props.2.2 with
                ⟨hr_l, hr1, hr2, hr_m, hr_cov⟩
              let φ_rem := H_rem.map fun v => (v, L.getD (posIn H_rem v) dP)
              have hW_ne : (W.filter fun y => !(R.adj (L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u₀)) dP) y) &&
                  !(R.adj (L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u₀)) dP) y)) ≠ [] := by
                intro h; dsimp only [wfn] at hu₀_pos; rw [h] at hu₀_pos; simp at hu₀_pos
              rcases List.exists_mem_of_ne_nil _ hW_ne with ⟨y₀, hy₀⟩
              have hy₀' := List.mem_filter.mp hy₀
              have hV3_1'' : ((φ_free ++ φ_rem).map Prod.fst).Nodup :=
                (hCombine_φ φ_free φ_rem hf_l hf1 hf2 hf_m hr_l hr1 hr2 hr_m).2.1
              have hboth0 : s2Nbr1 H hℓ_pos u₀ ∈ H_rem ∧ s2Nbr2 H hℓ_pos u₀ ∈ H_rem := by
                have := (List.mem_filter.mp hu₀).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
              have hl1 : lookupPair dP (φ_free ++ φ_rem) (s2Nbr1 H hℓ_pos u₀) = L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u₀)) dP :=
                lookupPair_mem_snd dP (φ_free ++ φ_rem) hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth0.1))
              have hl2 : lookupPair dP (φ_free ++ φ_rem) (s2Nbr2 H hℓ_pos u₀) = L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u₀)) dP :=
                lookupPair_mem_snd dP (φ_free ++ φ_rem) hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth0.2))
              refine hFinish_Min φ_rem [(u₀, y₀)] hr_l hr1 hr2 hr_m (by simp [hr'_eq1])
                (by simp) (by simp) (fun q hq => by
                  simp only [List.mem_singleton] at hq; subst hq
                  exact ⟨hu₀, hy₀'.1, by rw [hl1, hl2]; exact hy₀'.2⟩)
            · -- `2 ≤ r'` and `d0 < r'`
              have hr'2 : 2 ≤ r' := by omega
              rcases hcore_b hd0_lt_r' with ⟨hBr1_pack, hBr2_pack⟩
              rcases hBr1_pack hr'2 with ⟨hw_jdm, hB1⟩
              change w * (j - 1) * (r' - 1) + dm * w < j * dm * dm at hB1
              let I_s := sortDesc ufn I_rem
              have hIs_nd : I_s.Nodup := nodup_sortDesc ufn hIrem_nd
              have hIs_len : I_s.length = q := length_sortDesc ufn I_rem
              have hIs_pw : I_s.Pairwise (fun a b => ufn a ≥ ufn b) := sortDesc_pairwise ufn I_rem
              have hIs_sub : ∀ x ∈ I_s, x ∈ I_rem := fun x hx => (mem_sortDesc ufn x I_rem).mp hx
              let d := q - j
              have hd_ge1 : 1 ≤ d := by dsimp only [d, q, j]; omega
              -- Helper for window `W_a := (I_s.drop a).take j` (`a ≤ d`)
              have hWin_props : ∀ a, a ≤ d →
                  let W_a := (I_s.drop a).take j
                  W_a.length = j ∧ W_a.Nodup ∧ (∀ x ∈ W_a, x ∈ I_rem) ∧
                  (∀ x ∈ W_a, dm ≤ ufn x ∧ ufn x ≤ ufn (I_s.getD a dP)) := by
                intro a ha W_a
                have ha_lt : a < I_s.length := by rw [hIs_len]; omega
                have hdrop_len : (I_s.drop a).length = q - a := by rw [List.length_drop, hIs_len]
                have hWa_len : W_a.length = j := List.length_take_of_le (by omega)
                have hnd1 : (I_s.take a ++ I_s.drop a).Nodup := by rw [List.take_append_drop]; exact hIs_nd
                have hnd2 : (W_a ++ (I_s.drop a).drop j).Nodup := by
                  dsimp only [W_a]; rw [List.take_append_drop]; exact (List.nodup_append.mp hnd1).2.1
                have hWa_nd : W_a.Nodup := (List.nodup_append.mp hnd2).1
                have hWa_sub : ∀ x ∈ W_a, x ∈ I_rem := fun x hx => by
                  have hx_drop : x ∈ I_s.drop a := (List.take_append_drop j (I_s.drop a)) ▸ List.mem_append_left _ hx
                  have hx_Is : x ∈ I_s := (List.take_append_drop a I_s) ▸ List.mem_append_right _ hx_drop
                  exact hIs_sub x hx_Is
                have hpw_drop : (I_s.drop a).Pairwise (fun x y => ufn x ≥ ufn y) := by
                  have : (I_s.take a ++ I_s.drop a).Pairwise (fun x y => ufn x ≥ ufn y) := by
                    rw [List.take_append_drop]; exact hIs_pw
                  exact (List.pairwise_append.mp this).2.1
                have hdrop_eq := drop_eq_getD_cons dP I_s a ha_lt
                rw [hdrop_eq] at hpw_drop
                have hpw_head := (List.pairwise_cons.mp hpw_drop).1
                have hWa_bd : ∀ x ∈ W_a, dm ≤ ufn x ∧ ufn x ≤ ufn (I_s.getD a dP) := fun x hx => by
                  refine ⟨hufn_ge x, ?_⟩
                  have hx_drop : x ∈ I_s.drop a := (List.take_append_drop j (I_s.drop a)) ▸ List.mem_append_left _ hx
                  rw [hdrop_eq] at hx_drop
                  rcases List.mem_cons.mp hx_drop with rfl | hxtl
                  · exact Nat.le_refl _
                  · exact hpw_head x hxtl
                exact ⟨hWa_len, hWa_nd, hWa_sub, hWa_bd⟩
              by_cases hd0_eq_r'1 : d0 = r' - 1
              · -- Subcase `d0 = r' - 1`: `W_0` + `bipartite_matching_of_mindeg_eq`!
                have h3M : 3 * M ≤ p := by dsimp only [d0] at hd0_eq_r'1; split at hd0_eq_r'1 <;> omega
                have hd0_eq : d0 = p - 3 * M := by dsimp only [d0]; simp [h3M]
                have hW0p := hWin_props 0 (by omega)
                let W_0 := (I_s.drop 0).take j
                rcases exists_kTuple_pair_sum_ge j j hj2 (Nat.le_refl j) W_0 hW0p.2.1 hW0p.1
                    S_pairs hSpairs_in wfn dP with ⟨L, hL_mem, hL_avg⟩
                have hL_props := mem_kTuples_props j W_0 hW0p.2.1 L hL_mem
                have hcs := cauchy_schwarz_wfn_total R W W_0 hW0p.2.1 dm (by rw [hW_len, hW0p.1]; omega)
                  (fun a ha => (hW0p.2.2.2 a ha).1)
                dsimp only at hcs
                rw [hW_len, hW0p.1] at hcs
                let totalW := (W_0.map fun a => ((W_0.erase a).map fun b => wfn a b).sum).sum
                let E_L := (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum
                have hEL_gt : s' * (r' - 1) < E_L := by
                  have h1 : w * j * (j - 1) * (s' * (r' - 1)) < w * j * (j - 1) * E_L := by
                    have hb1 : s' * j * (w * (j - 1) * (r' - 1)) < s' * j * (dm * (j * dm - w)) := by
                      have hd_sub : dm * (j * dm - w) + dm * w = j * dm * dm := by
                        rw [Nat.mul_sub_left_distrib]
                        have hle : dm * w ≤ dm * (j * dm) := Nat.mul_le_mul_left dm (by omega)
                        have hc : dm * (j * dm) = j * dm * dm := by grind
                        omega
                      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
                    have h2 : s' * (j * dm * (j * dm - w)) ≤ s' * (w * totalW) :=
                      Nat.mul_le_mul_left s' hcs
                    have h3 : w * (S_pairs.length * totalW) ≤ w * (j * (j - 1) * E_L) :=
                      Nat.mul_le_mul_left w hL_avg
                    rw [hSpairs_len] at h3
                    have ha1 : w * j * (j - 1) * (s' * (r' - 1)) = s' * j * (w * (j - 1) * (r' - 1)) := by grind
                    have ha2 : s' * j * (dm * (j * dm - w)) = s' * (j * dm * (j * dm - w)) := by grind
                    have ha3 : s' * (w * totalW) = w * (s' * totalW) := by grind
                    have ha4 : w * (j * (j - 1) * E_L) = w * j * (j - 1) * E_L := by grind
                    omega
                  exact Nat.lt_of_mul_lt_mul_left h1
                rcases tuple_pairs_props H_rem I_rem L dℓ dP hHrem_nd hHrem_len hL_props.1 hL_props.2.1
                    (fun x hx => hW0p.2.2.1 x (hL_props.2.2 x hx)) with
                  ⟨hr_l, hr1, hr2, hr_m, hr_cov⟩
                let φ_rem := H_rem.map fun v => (v, L.getD (posIn H_rem v) dP)
                let φV3 := φ_free ++ φ_rem
                have hV3_1'' : (φV3.map Prod.fst).Nodup :=
                  (hCombine_φ φ_free φ_rem hf_l hf1 hf2 hf_m hr_l hr1 hr2 hr_m).2.1
                let E : Fin ℓ → Fin p → Bool := fun u y =>
                  !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
                  !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
                have hlookup_Sin : ∀ u ∈ S_in,
                    lookupPair dP φV3 (s2Nbr1 H hℓ_pos u) = L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∧
                    lookupPair dP φV3 (s2Nbr2 H hℓ_pos u) = L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∧
                    L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∈ W_0 ∧
                    L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∈ W_0 := by
                  intro u hu
                  have hboth := (List.mem_filter.mp hu).2
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
                  have hl1 := lookupPair_mem_snd dP φV3 hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth.1))
                  have hl2 := lookupPair_mem_snd dP φV3 hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth.2))
                  have hp1 : posIn H_rem (s2Nbr1 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.1
                  have hp2 : posIn H_rem (s2Nbr2 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.2
                  have hm1 : L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∈ W_0 := by
                    rw [getD_eq_listAt dP L _ hp1]; exact hL_props.2.2 _ (listAt_mem dP L _ hp1)
                  have hm2 : L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∈ W_0 := by
                    rw [getD_eq_listAt dP L _ hp2]; exact hL_props.2.2 _ (listAt_mem dP L _ hp2)
                  exact ⟨hl1, hl2, hm1, hm2⟩
                have hE_sum : (S_in.map fun u => (W.filter fun y => E u y).length).sum = E_L := by
                  dsimp only [E_L, S_pairs]; rw [List.map_map]
                  congr 1; apply List.map_congr_left; intro u hu
                  have hl := hlookup_Sin u hu
                  have hcf := filter_length_congr W (fun y => !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
                      !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y))
                    (fun y => !(R.adj (L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP) y) &&
                      !(R.adj (L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP) y))
                    (fun y _ => by rw [hl.1, hl.2.1])
                  exact hcf
                have hdegMin : ∀ u ∈ S_in, r' - 1 ≤ (W.filter fun y => E u y).length := by
                  intro u hu
                  have hl := hlookup_Sin u hu
                  let x1 := L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP
                  let x2 := L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP
                  have hge := pair_deg_ge_of_adj R W hW_nd x1 x2 M dm (hufn_ge x1) (hR_deg x2)
                  have heq : (W.filter fun y => E u y).length =
                      (W.filter fun y => !(R.adj x1 y) && !(R.adj x2 y)).length :=
                    filter_length_congr W _ _ (fun y _ => by dsimp only [E]; rw [hl.1, hl.2.1])
                  have h_r1_eq : r' - 1 = dm - M := r1_eq_dm_sub_M p M r' d0 dm hd0_eq_r'1 hd0_eq rfl
                  rw [heq, h_r1_eq]
                  exact hge
                rcases bipartite_matching_of_mindeg_eq E S_in W r' hSin_nd hW_nd hr'_ge1 hr'_le_s' hdegMin (by rw [hE_sum]; exact hEL_gt) with
                  ⟨Mat_raw, hMat_ge, hMat1_r, hMat2_r, hMatmem_r⟩
                let Mat_in := Mat_raw.take r'
                have hMin_l : Mat_in.length = r' := List.length_take_of_le hMat_ge
                have hMin_1 : (Mat_in.map Prod.fst).Nodup := by
                  have hnd1 : ((Mat_raw.map Prod.fst).take r' ++ (Mat_raw.map Prod.fst).drop r').Nodup := by
                    rw [List.take_append_drop]; exact hMat1_r
                  dsimp only [Mat_in]; rw [List.map_take]; exact (List.nodup_append.mp hnd1).1
                have hMin_2 : (Mat_in.map Prod.snd).Nodup := by
                  have hnd2 : ((Mat_raw.map Prod.snd).take r' ++ (Mat_raw.map Prod.snd).drop r').Nodup := by
                    rw [List.take_append_drop]; exact hMat2_r
                  dsimp only [Mat_in]; rw [List.map_take]; exact (List.nodup_append.mp hnd2).1
                have hMin_sub : ∀ pr ∈ Mat_in, pr ∈ Mat_raw := fun pr hpr =>
                  (List.take_append_drop r' Mat_raw) ▸ List.mem_append_left _ hpr
                exact hFinish_Min φ_rem Mat_in hr_l hr1 hr2 hr_m hMin_l hMin_1 hMin_2
                  (fun pr hpr => hMatmem_r pr (hMin_sub pr hpr))
              · -- Main Case `d0 + 2 ≤ r'`: Sliding Window Exponential Blowup + Minimum-Degree König!
                have hd02 : d0 + 2 ≤ r' := by omega
                rcases hBr2_pack hd02 with ⟨hAmp, hBase⟩
                have hs'eq : s - st = s' := by
                  clear hW_len hW_nI hR_deg hW_bad_exact hIfree_prop hIrem_prop hWin_props
                  dsimp only [s', st]; omega
                rw [hs'eq] at hAmp hBase
                let α := r' - 1 - d0
                let β := (M - t + 1 + d0) * d0
                let m_step := min (M - t) (j - 1)
                let U_gap := ℓ - 1 - dm
                let A := s' * (2 * j * dm - w)
                let B_j := s' * dm * (j * dm - w) - w * (j - 1) * (α * dm + β)
                let C_j := w * (j - 1) * α
                let B_tot := j * B_j
                let C_co := j * C_j
                -- Either some window `a ≤ d` succeeds (`∃ a ≤ d, ...`), OR every window `a ≤ d` fails!
                by_cases hwin_ok : ∃ a : Nat, a ≤ d ∧
                    (let W_a := (I_s.drop a).take j
                     ∃ L ∈ kTuples W_a j,
                       s' * (r' - 1) < (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum ∧
                       α * ufn (I_s.getD a dP) + β < (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum)
                · rcases hwin_ok with ⟨a, ha, L, hL_mem, hE0, hE1⟩
                  have hWap := hWin_props a ha
                  let W_a := (I_s.drop a).take j
                  have hL_props := mem_kTuples_props j W_a hWap.2.1 L hL_mem
                  rcases tuple_pairs_props H_rem I_rem L dℓ dP hHrem_nd hHrem_len hL_props.1 hL_props.2.1
                      (fun x hx => hWap.2.2.1 x (hL_props.2.2 x hx)) with
                    ⟨hr_l, hr1, hr2, hr_m, hr_cov⟩
                  let φ_rem := H_rem.map fun v => (v, L.getD (posIn H_rem v) dP)
                  let φV3 := φ_free ++ φ_rem
                  have hV3_1'' : (φV3.map Prod.fst).Nodup :=
                    (hCombine_φ φ_free φ_rem hf_l hf1 hf2 hf_m hr_l hr1 hr2 hr_m).2.1
                  let E : Fin ℓ → Fin p → Bool := fun u y =>
                    !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
                    !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
                  have hlookup_Sin : ∀ u ∈ S_in,
                      lookupPair dP φV3 (s2Nbr1 H hℓ_pos u) = L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∧
                      lookupPair dP φV3 (s2Nbr2 H hℓ_pos u) = L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∧
                      L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∈ W_a ∧
                      L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∈ W_a := by
                    intro u hu
                    have hboth := (List.mem_filter.mp hu).2
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
                    have hl1 := lookupPair_mem_snd dP φV3 hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth.1))
                    have hl2 := lookupPair_mem_snd dP φV3 hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth.2))
                    have hp1 : posIn H_rem (s2Nbr1 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.1
                    have hp2 : posIn H_rem (s2Nbr2 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.2
                    have hm1 : L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∈ W_a := by
                      rw [getD_eq_listAt dP L _ hp1]; exact hL_props.2.2 _ (listAt_mem dP L _ hp1)
                    have hm2 : L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∈ W_a := by
                      rw [getD_eq_listAt dP L _ hp2]; exact hL_props.2.2 _ (listAt_mem dP L _ hp2)
                    exact ⟨hl1, hl2, hm1, hm2⟩
                  have hE_sum : (S_in.map fun u => (W.filter fun y => E u y).length).sum =
                      (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum := by
                    dsimp only [S_pairs]; rw [List.map_map]
                    congr 1; apply List.map_congr_left; intro u hu
                    have hl := hlookup_Sin u hu
                    exact filter_length_congr W _ _ (fun y _ => by dsimp only [E, Function.comp]; rw [hl.1, hl.2.1])
                  have hdegMin : ∀ u ∈ S_in, d0 ≤ (W.filter fun y => E u y).length := by
                    intro u hu
                    by_cases hd0_pos : 3 * M ≤ p
                    · have hd0_eq : d0 = p - 3 * M := by dsimp only [d0]; simp [hd0_pos]
                      have hl := hlookup_Sin u hu
                      let x1 := L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP
                      let x2 := L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP
                      have hge := pair_deg_ge_of_adj R W hW_nd x1 x2 M dm (hufn_ge x1) (hR_deg x2)
                      have heq : (W.filter fun y => E u y).length =
                          (W.filter fun y => !(R.adj x1 y) && !(R.adj x2 y)).length :=
                        filter_length_congr W _ _ (fun y _ => by dsimp only [E]; rw [hl.1, hl.2.1])
                      have hd0_le : d0 ≤ dm - M := d0_le_dm_sub_M p M d0 dm hd0_eq rfl
                      rw [heq]
                      exact Nat.le_trans hd0_le hge
                    · have : d0 = 0 := by dsimp only [d0]; simp [hd0_pos]
                      rw [this]; exact Nat.zero_le _
                  have hdegMax : ∀ u ∈ S_in, (W.filter fun y => E u y).length ≤ ufn (I_s.getD a dP) := by
                    intro u hu
                    have hl := hlookup_Sin u hu
                    have hua := (hWap.2.2.2 _ hl.2.2.1).2
                    have hle : (W.filter fun y => E u y).length ≤ (W.filter fun y => !(R.adj (L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP) y)).length :=
                      filter_length_le_of_imp W _ _ (fun y _ hy => by
                        dsimp only [E] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
                        rw [hl.1] at hy; rw [hy.1]; rfl)
                    exact Nat.le_trans hle hua
                  have hr_M : r + M = t + s := by
                    have hM_le_ℓ : M ≤ ℓ := Nat.le_of_lt hMlt
                    calc r + M = ℓ := Nat.sub_add_cancel hM_le_ℓ
                      _ = t + s := hts.symm
                  have hβ_eq : (S_in.length - (r' - 1 - d0)) * d0 = β :=
                    beta_factor_eq s st t M r r' s' d0 hS_split hr_M hr'_add hd02 htM
                  rcases bipartite_matching_of_mindeg_edge_bound E S_in W r' d0 (ufn (I_s.getD a dP))
                      hSin_nd hW_nd hr'_le_s' (by omega) hdegMin hdegMax
                      (by rw [hE_sum]; exact hE0) (by rw [hE_sum, hβ_eq]; exact hE1) with
                    ⟨Mat_raw, hMat_ge, hMat1_r, hMat2_r, hMatmem_r⟩
                  let Mat_in := Mat_raw.take r'
                  have hMin_l : Mat_in.length = r' := List.length_take_of_le hMat_ge
                  have hMin_1 : (Mat_in.map Prod.fst).Nodup := by
                    have hnd1 : ((Mat_raw.map Prod.fst).take r' ++ (Mat_raw.map Prod.fst).drop r').Nodup := by
                      rw [List.take_append_drop]; exact hMat1_r
                    dsimp only [Mat_in]; rw [List.map_take]; exact (List.nodup_append.mp hnd1).1
                  have hMin_2 : (Mat_in.map Prod.snd).Nodup := by
                    have hnd2 : ((Mat_raw.map Prod.snd).take r' ++ (Mat_raw.map Prod.snd).drop r').Nodup := by
                      rw [List.take_append_drop]; exact hMat2_r
                    dsimp only [Mat_in]; rw [List.map_take]; exact (List.nodup_append.mp hnd2).1
                  have hMin_sub : ∀ pr ∈ Mat_in, pr ∈ Mat_raw := fun pr hpr =>
                    (List.take_append_drop r' Mat_raw) ▸ List.mem_append_left _ hpr
                  exact hFinish_Min φ_rem Mat_in hr_l hr1 hr2 hr_m hMin_l hMin_1 hMin_2
                    (fun pr hpr => hMatmem_r pr (hMin_sub pr hpr))
                · -- Contradiction from all windows failing!
                  exfalso
                  let δ : Nat → Nat := fun i => ufn (I_s.getD i dP) - dm
                  have hU_bd : ∀ i ≤ d + j - 1, δ i ≤ U_gap := by
                    intro i hi
                    have hi_q : i < I_s.length := by rw [hIs_len]; dsimp only [d] at hi; omega
                    have hmem : I_s.getD i dP ∈ I_rem := by
                      rw [getD_eq_listAt dP I_s i hi_q]
                      exact hIs_sub _ (listAt_mem dP I_s i hi_q)
                    have hlt := (hIrem_prop _ hmem).2
                    have hlt1 : ufn (I_s.getD i dP) ≤ ℓ - 1 := Nat.le_sub_one_of_lt hlt
                    exact Nat.sub_le_sub_right hlt1 dm
                  have hstep_win : ∀ a ≤ d, A * ((List.range j).map fun i => δ (a + i)).sum + B_tot ≤ C_co * δ a := by
                    intro a ha
                    have hWap := hWin_props a ha
                    let W_a := (I_s.drop a).take j
                    rcases exists_kTuple_pair_sum_ge j j hj2 (Nat.le_refl j) W_a hWap.2.1 hWap.1
                        S_pairs hSpairs_in wfn dP with ⟨L, hL_mem, hL_avg⟩
                    let totalW := (W_a.map fun x => ((W_a.erase x).map fun b => wfn x b).sum).sum
                    let E_L := (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum
                    -- Branch 1 holds for `W_a`, so `s' * (r' - 1) < E_L`
                    have hE0_ok : s' * (r' - 1) < E_L := by
                      have hcs := cauchy_schwarz_wfn_total R W W_a hWap.2.1 dm (by rw [hW_len, hWap.1]; omega)
                        (fun x hx => (hWap.2.2.2 x hx).1)
                      dsimp only at hcs; rw [hW_len, hWap.1] at hcs
                      change j * dm * (j * dm - w) ≤ w * totalW at hcs
                      have havg_a : s' * totalW ≤ j * (j - 1) * E_L := by
                        have h0 := hL_avg; rw [hSpairs_len] at h0; exact h0
                      have hs'_pos : 0 < s' := by dsimp only [s'] at hr'_le_s' ⊢; omega
                      have hw_pos : 0 < w := by dsimp only [w]; omega
                      exact el_gt_branch1 w j r' s' dm totalW E_L hj2 hs'_pos hw_jdm hw_pos hB1 hcs havg_a
                    have hE1_fail : E_L ≤ α * ufn (I_s.getD a dP) + β := by
                      apply Classical.byContradiction; intro hgt
                      exact hwin_ok ⟨a, ha, L, hL_mem, hE0_ok, by omega⟩
                    -- Exact `S_sum = j * dm + S_win`
                    let S_win := ((List.range j).map fun i => δ (a + i)).sum
                    let S_sum := (W_a.map ufn).sum
                    have hS_sum_eq : S_sum = j * dm + S_win := by
                      have hm1 := take_drop_map_eq_range dP ufn j I_s a (by rw [hIs_len]; dsimp only [d] at ha; omega)
                      have hm2 : (List.range j).map (fun i => ufn (I_s.getD (a + i) dP)) =
                          (List.range j).map (fun i => dm + δ (a + i)) := by
                        apply List.map_congr_left; intro i hi
                        have hi_q : a + i < I_s.length := by rw [List.mem_range] at hi; rw [hIs_len]; dsimp only [d] at ha; omega
                        have hge := hufn_ge (I_s.getD (a + i) dP)
                        dsimp only [δ]; omega
                      dsimp only [S_sum, W_a]
                      rw [hm1, hm2, sum_map_add, sum_map_const, List.length_range]
                    have hcs := cauchy_schwarz_wfn_total_sum R W W_a (by
                      change W.length ≤ S_sum
                      rw [hW_len, hS_sum_eq]; omega)
                    rw [hW_len] at hcs
                    change S_sum * (S_sum - w) ≤ w * totalW at hcs
                    rw [hS_sum_eq] at hcs
                    have havg_a : s' * totalW ≤ j * (j - 1) * E_L := by
                      have h0 := hL_avg; rw [hSpairs_len] at h0; exact h0
                    have hu_a : ufn (I_s.getD a dP) = dm + δ a := by
                      have := hufn_ge (I_s.getD a dP); dsimp only [δ]; omega
                    have hBase_pos : w * (j - 1) * (α * dm + β) ≤ s' * dm * (j * dm - w) := by
                      change C_j * U_gap < 3 * B_j at hBase
                      have : 0 < 3 * B_j := Nat.lt_of_le_of_lt (Nat.zero_le (C_j * U_gap)) hBase
                      dsimp only [B_j] at this; omega
                    exact step_win_of_cs j w dm s' α β A B_j C_j B_tot C_co (ufn (I_s.getD a dP)) (δ a)
                      S_win E_L totalW (Nat.le_of_lt hw_jdm) (Nat.le_of_lt hj2) hu_a hcs havg_a hE1_fail hBase_pos
                      rfl rfl rfl rfl rfl
                  have hBtot_pos : 0 < B_tot := by
                    change C_j * U_gap < 3 * B_j at hBase
                    have h1 : 0 < 3 * B_j := Nat.lt_of_le_of_lt (Nat.zero_le (C_j * U_gap)) hBase
                    exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hj2) (pos_of_three_mul_pos _ h1)
                  have hm_d : m_step ≤ d := min_le_q_sub_j M t m_f q d j m_step hI_split rfl rfl rfl hm_f_lt htM
                  have hm_j : m_step ≤ j - 1 := by dsimp only [m_step]; exact Nat.min_le_right _ _
                  have hAmp' : 9 * C_co ≤ 5 * m_step * A := by
                    have heq : j * C_j = C_co := rfl
                    rw [← heq]; exact hAmp
                  have hBase' : C_co * U_gap < 3 * B_tot := by
                    change C_j * U_gap < 3 * B_j at hBase
                    have h1 := Nat.mul_lt_mul_of_pos_left hBase (Nat.lt_of_lt_of_le (by decide : 0 < 2) hj2)
                    dsimp only [C_co, B_tot]
                    have hl : j * (C_j * U_gap) = j * C_j * U_gap := (Nat.mul_assoc _ _ _).symm
                    have hr : j * (3 * B_j) = 3 * (j * B_j) := by grind
                    rw [← hl, ← hr]; exact h1
                  exact window_blowup_contradiction δ d j m_step A B_tot C_co U_gap
                    hm_d hm_j hj2 hm_pos hstep_win hU_bd hBtot_pos hAmp' hBase'

/-! ## Section 7: Main Lower Bound Theorems for Erdős #1182 -/

theorem simple_three_good_of_11e_le {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hGc : G.IsConnected) (hGe : 11 * G.edgeCount ≤ 13 * n - 1) :
    G.IsThreeGood := by
  intro R htf
  let p := 2 * n - 1
  rcases R.exists_maxIndep with ⟨I, hI, hImax⟩
  by_cases hMge : n ≤ I.length
  · exact embeds_of_indep_ge G R I hI hMge
  · by_cases hMeq : I.length = n - 1
    · have hlt3n : 2 * G.edgeCount < 3 * n := by omega
      exact embeds_of_alpha_eq_pred hn G hlt3n R htf I hI hImax hMeq
    · have hMle : I.length ≤ n - 2 := by omega
      have hdegR : ∀ y : Fin (2 * n - 1), R.deg y ≤ n - 2 := fun y =>
        Nat.le_trans (hImax _ (R.deg_le_indep_of_triangleFree htf y)) hMle
      let k := p / 11
      have hk_mul : 11 * k ≤ p := by
        have := Nat.div_mul_le_self p 11
        omega
      have hp_lt : p < 11 * (k + 1) := by
        have hdm := Nat.div_add_mod p 11
        have hmod : p % 11 < 11 := Nat.mod_lt _ (by omega)
        dsimp only [k]; omega
      have hG_le : G.edgeCount ≤ n + k := by
        have h13 : 13 * n - 1 = 11 * n + p := by dsimp only [p]; omega
        omega
      refine reduce_to_core (by omega) R htf hdegR (fun H hmc hkk' => ?_) n (by omega) (Nat.le_refl n) G hGc hG_le
      exact core_embeds_of_p_ge_11k H R hmc htf (by omega)

theorem erdos_1182_three_good {n : Nat} (hn : 4 ≤ n) (G : PropGraph n)
    (hGc : G.IsConnected) (hGe : 11 * G.edgeCount ≤ 13 * n - 1) :
    G.IsThreeGood := by
  intro R htf
  rw [PropGraph.embedsInCompl_iff]
  exact simple_three_good_of_11e_le hn G.toSimpleGraph
    ((PropGraph.isConnected_iff G).mp hGc) hGe
    R.toSimpleGraph ((PropGraph.isTriangleFree_iff R).mp htf)

theorem le_foldl_max : ∀ (L : List Nat) (a x : Nat), x ∈ L → x ≤ L.foldl max a
  | [], _, _, hx => by cases hx
  | y :: ys, a, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · have h0 : x ≤ max a x := Nat.le_max_right a x
      have hmono : ∀ (K : List Nat) (b c : Nat), b ≤ c → b ≤ K.foldl max c := by
        intro K
        induction K with
        | nil => intro b c hbc; exact hbc
        | cons z zs ih =>
          intro b c hbc
          simp only [List.foldl_cons]
          exact ih b (max c z) (Nat.le_trans hbc (Nat.le_max_left c z))
      exact hmono ys x (max a x) h0
    · exact le_foldl_max ys (max a y) x hys

theorem erdos_1182_lower_bound (n : Nat) (hn : 4 ≤ n) :
    11 * F n ≥ 13 * n - 11 := by
  let q := (13 * n - 1) / 11
  have hq_mul : 11 * q ≤ 13 * n - 1 := by
    have := Nat.div_mul_le_self (13 * n - 1) 11
    omega
  have hq_ge : 13 * n - 1 < 11 * (q + 1) := by
    have hdm := Nat.div_add_mod (13 * n - 1) 11
    have hmod : (13 * n - 1) % 11 < 11 := Nat.mod_lt _ (by omega)
    dsimp only [q]; omega
  have hq_le_K : q ≤ n * (n - 1) / 2 := by
    apply Classical.byContradiction
    intro hno
    have hgt : n * (n - 1) / 2 + 1 ≤ q := by omega
    have h3n : 3 * n ≤ n * (n - 1) := by
      rw [Nat.mul_comm 3 n]
      exact Nat.mul_le_mul_left n (by omega)
    have hdm2 := Nat.div_add_mod (n * (n - 1)) 2
    have hmod2 : (n * (n - 1)) % 2 ≤ 1 := by
      have := Nat.mod_lt (n * (n - 1)) (by omega : 0 < 2); omega
    have hnn_le : n * (n - 1) ≤ 2 * q - 1 := by omega
    omega
  have hq_mem : q ∈ ((List.range (n * (n - 1) / 2 + 1)).filter fun q' =>
      letI := Classical.propDecidable
      decide (∀ G : PropGraph n, G.IsConnected → G.edgeCount ≤ q' → G.IsThreeGood)) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    letI := Classical.propDecidable
    rw [decide_eq_true_iff]
    intro G hGc hGe
    exact erdos_1182_three_good hn G hGc (Nat.le_trans (Nat.mul_le_mul_left 11 hGe) hq_mul)
  have hq_le_F : q ≤ F n := le_foldl_max _ 0 q hq_mem
  omega

theorem erdos_1182_beats_seven_sixths (n : Nat) (hn : 67 ≤ n) :
    6 * F n > 7 * n := by
  have hlb := erdos_1182_lower_bound n (by omega)
  omega

theorem erdos_1182_beats_previous_record (n : Nat) (hn : 73 ≤ n) :
    119 * F n > 139 * n := by
  have hlb := erdos_1182_lower_bound n (by omega)
  omega

end Erdos1182LowerBound

end
