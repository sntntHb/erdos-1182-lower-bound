/-!
# Erdős Problem #1182: Unconditional World-Record Lower Bound `F(n) ≥ (139/119) n - O(1) > (7/6) n`

Formalized in pure Lean 4.36.0 core with zero external imports and only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We prove that for every `n ≥ 4`, every connected simple graph `G` on `n` vertices with
`119 * e(G) ≤ 139 * n - 10` (equivalently `e(G) ≤ n + ⌊10(2n - 1) / 119⌋`) is `3`-good:
every triangle-free simple graph `R` on `2n - 1` vertices contains `G` in its complement `Rᶜ`.
In particular `119 * F(n) ≥ 139 * n - 128` for all `n ≥ 4`, and `6 * F(n) > 7 * n` for all `n ≥ 769`.
-/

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

/-! ## Section 5: Exact Pure-`Nat` Polynomial Certificates for Subcase 3c -/

theorem poly_S0_gt_w (rx v z : Nat) :
    let d0 := 100 * rx + 19 * v + z + 119
    let w0 := 169 * rx + 69 * v + 2 * z + 238
    let m0 := 1160 * rx + 1200 * v + 19 * z + 2670
    930 * w0 < m0 * d0 := by
  intro d0 w0 m0
  have hid : m0 * d0 = 930 * w0 +
      (116000 * rx * rx + 142040 * rx * v + 3060 * rx * z + 247870 * rx +
       22800 * v * v + 1561 * v * z + 129360 * v + 19 * z * z + 3071 * z + 96390) := by
    dsimp only [d0, w0, m0]
    grind
  omega

theorem poly_A_I (rx v z : Nat) :
    let r1 := rx + 1
    let s1 := 1500 * r1 + 750 * v + 12 * z + 2250
    let d1 := 100 * r1 + 19 * v + z + 119
    let w1 := 169 * r1 + 69 * v + 2 * z + 238
    let wr1 := 200 * r1 + 69 * v + 2 * z + 238
    775 * r1 * wr1 * w1 ≤ 2 * s1 * d1 * d1 := by
  intro r1 s1 d1 w1 wr1
  have hid : 2 * s1 * d1 * d1 = 775 * r1 * wr1 * w1 +
      (3805000 * rx * rx * rx + 6667725 * rx * rx * v + 268050 * rx * rx * z + 59752950 * rx * rx +
       3093225 * rx * v * v + 291300 * rx * v * z + 54247350 * rx * v + 4700 * rx * z * z +
       1983500 * rx * z + 213774800 * rx + 541500 * v * v * v + 65664 * v * v * z +
       11500725 * v * v + 2412 * v * z * z + 927828 * v * z + 89170125 * v +
       24 * z * z * z + 14912 * z * z + 3126314 * z + 221551350) := by
    dsimp only [r1, s1, d1, w1, wr1]
    grind
  omega

theorem poly_P_I (rx v z : Nat) :
    let r1 := rx + 1
    let s1 := 1500 * r1 + 750 * v + 12 * z + 2250
    let d1 := 100 * r1 + 19 * v + z + 119
    let w1 := 169 * r1 + 69 * v + 2 * z + 238
    let wr1 := 200 * r1 + 69 * v + 2 * z + 238
    let m1 := 1160 * r1 + 1200 * v + 19 * z + 2670
    1860 * s1 * d1 * w1 + 775 * r1 * wr1 * w1 * m1 ≤ 2 * s1 * d1 * d1 * m1 := by
  intro r1 s1 d1 w1 wr1 m1
  have hid : 2 * s1 * d1 * d1 * m1 = (1860 * s1 * d1 * w1 + 775 * r1 * wr1 * w1 * m1) +
      (4413800000 * rx * rx * rx * rx + 12300561000 * rx * rx * rx * v + 383233000 * rx * rx * rx * z +
       36735572000 * rx * rx * rx + 11589411000 * rx * rx * v * v + 786254775 * rx * rx * v * z +
       108382662750 * rx * rx * v + 10544950 * rx * rx * z * z + 3056079550 * rx * rx * z +
       142141376500 * rx * rx + 4340010000 * rx * v * v * v + 484501515 * rx * v * v * z +
       72522177750 * rx * v * v + 13972620 * rx * v * z * z + 4563896610 * rx * v * z +
       325068625500 * rx * v + 117140 * rx * z * z * z + 59169340 * rx * z * z +
       8619215920 * rx * z + 285041755000 * rx + 649800000 * v * v * v * v +
       89085300 * v * v * v * z + 14045970000 * v * v * v + 4142016 * v * v * z * z +
       1404873975 * v * v * z + 110040321750 * v * v + 74628 * v * z * z * z +
       39582852 * v * z * z + 6564412335 * v * z + 323705763750 * v + 456 * z * z * z * z +
       330608 * z * z * z + 83702526 * z * z + 8299934710 * z + 226838995500) := by
    dsimp only [r1, s1, d1, w1, wr1, m1]
    grind
  omega

theorem poly_A_II (rx v z : Nat) :
    let r2 := rx + 22
    let s2 := 1400 * r2 + 750 * v + 12 * z + 2250
    let d2 := 100 * r2 + 19 * v + z + 119
    let w2 := 169 * r2 + 69 * v + 2 * z + 238
    let wr2 := 200 * r2 + 69 * v + 2 * z + 238
    775 * r2 * wr2 * w2 ≤ 2 * s2 * d2 * d2 := by
  intro r2 s2 d2 w2 wr2
  have hid : 2 * s2 * d2 * d2 = 775 * r2 * wr2 * w2 +
      (1805000 * rx * rx * rx + 5907725 * rx * rx * v + 228050 * rx * rx * z + 162707950 * rx * rx +
       3021025 * rx * v * v + 283700 * rx * v * z + 299947400 * rx * v + 4500 * rx * z * z +
       11434000 * rx * z + 4641141500 * rx + 541500 * v * v * v + 65664 * v * v * z +
       74870050 * v * v + 2412 * v * z * z + 6877928 * v * z + 3781094400 * v +
       24 * z * z * z + 109212 * z * z + 142582664 * z + 42637829700) := by
    dsimp only [r2, s2, d2, w2, wr2]
    grind
  omega

theorem poly_P_II (rx v z : Nat) :
    let r2 := rx + 22
    let s2 := 1400 * r2 + 750 * v + 12 * z + 2250
    let d2 := 100 * r2 + 19 * v + z + 119
    let w2 := 169 * r2 + 69 * v + 2 * z + 238
    let wr2 := 200 * r2 + 69 * v + 2 * z + 238
    let m2 := 1160 * r2 + 1200 * v + 19 * z + 2670
    1860 * s2 * d2 * w2 + 775 * r2 * wr2 * w2 * m2 ≤ 2 * s2 * d2 * d2 * m2 := by
  intro r2 s2 d2 w2 wr2 m2
  have hid : 2 * s2 * d2 * d2 * m2 = (1860 * s2 * d2 * w2 + 775 * r2 * wr2 * w2 * m2) +
      (2093800000 * rx * rx * rx * rx + 9018961000 * rx * rx * rx * v + 298833000 * rx * rx * rx * z +
       195616572000 * rx * rx * rx + 10593659000 * rx * rx * v * v + 714998775 * rx * rx * v * z +
       659822747750 * rx * rx * v + 9552950 * rx * rx * z * z + 21445536550 * rx * rx * z +
       6880888906500 * rx * rx + 4253370000 * rx * v * v * v + 474009715 * rx * v * v * z +
       514430143750 * rx * v * v + 13588220 * rx * v * z * z + 34376639560 * rx * v * z +
       16078429462000 * rx * v + 113340 * rx * z * z * z + 457342840 * rx * z * z +
       513262480220 * rx * z + 107993995378000 * rx + 649800000 * v * v * v * v +
       89085300 * v * v * v * z + 103280100000 * v * v * v + 4142016 * v * v * z * z +
       11348586190 * v * v * z + 6239239761500 * v * v + 74628 * v * z * z * z +
       324551072 * v * z * z + 413013433720 * v * z + 130499854221000 * v +
       456 * z * z * z * z + 2706948 * z * z * z + 5472992816 * z * z +
       4096462223980 * z + 638009330271000) := by
    dsimp only [r2, s2, d2, w2, wr2, m2]
    grind
  omega

/-! ## Section 6: Minimal Core Embedding Theorem (`10p ≥ 119k`) -/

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
    (hmc : H.IsMinCore k) (htf : R.IsTriangleFree) (hp : 119 * k ≤ 10 * p)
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

private theorem subcase_3c_mono
    (r_ wg w M₁ s_in dm d W WR M1S s_lb wr_ub m_lb : Nat)
    (hr_pos : 1 ≤ r_) (hwg_pos : 1 ≤ wg) (hw_pos : 1 ≤ w)
    (hd_eq : d = 31 * dm) (hW_eq : W = 31 * w) (hWR_eq : WR = 62 * wg)
    (hM1S_eq : M1S = 930 * M₁) (hM1_ge : 1 ≤ M₁)
    (hw_lt : w < M₁ * dm)
    (hA : 775 * r_ * wr_ub * W ≤ 2 * s_lb * d * d)
    (hP : 1860 * s_lb * d * W + 775 * r_ * wr_ub * W * m_lb ≤ 2 * s_lb * d * d * m_lb)
    (hs_le : s_lb ≤ 775 * s_in) (hwr_le : WR ≤ wr_ub) (hm_le : m_lb ≤ M1S) :
    r_ * wg * w * (M₁ - 1) < s_in * dm * (M₁ * dm - w) := by
  let A := 775 * r_ * wr_ub * W
  let B := 2 * s_lb * d * d
  let C := 1860 * s_lb * d * W
  have h1 : A * (M1S - m_lb) ≤ B * (M1S - m_lb) := Nat.mul_le_mul_right _ hA
  have h2 : A * M1S = A * m_lb + A * (M1S - m_lb) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm_le]
  have h3 : B * M1S = B * m_lb + B * (M1S - m_lb) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm_le]
  have hP' : C + A * M1S ≤ B * M1S := by
    have hP_abc : C + A * m_lb ≤ B * m_lb := hP
    omega
  let rem := M₁ * dm - w
  have hdW_le : 930 * W ≤ d * M1S := by
    rw [hd_eq, hW_eq, hM1S_eq]
    have hprod : 28830 * w ≤ 28830 * (M₁ * dm) := Nat.mul_le_mul_left 28830 (Nat.le_of_lt hw_lt)
    have hl : 930 * (31 * w) = 28830 * w := by omega
    have hr : 31 * dm * (930 * M₁) = 28830 * (M₁ * dm) := by grind
    omega
  have hB_rem : B * M1S = C + 2 * s_lb * d * (d * M1S - 930 * W) := by
    rw [Nat.mul_sub_left_distrib]
    have hc1 : 2 * s_lb * d * (930 * W) = C := by dsimp only [C]; grind
    have hc2 : 2 * s_lb * d * (d * M1S) = B * M1S := by dsimp only [B]; grind
    omega
  have hA_le : A * M1S ≤ 2 * (775 * s_in) * d * (d * M1S - 930 * W) := by
    have ha : A * M1S ≤ 2 * s_lb * d * (d * M1S - 930 * W) := by omega
    have hb : 2 * s_lb * d * (d * M1S - 930 * W) ≤ 2 * (775 * s_in) * d * (d * M1S - 930 * W) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs_le))
    exact Nat.le_trans ha hb
  have hpos_core : 0 < 775 * r_ * WR * W :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hr_pos) (by rw [hWR_eq]; omega)) (by rw [hW_eq]; omega)
  have hM1_lt : 930 * (M₁ - 1) < M1S := by rw [hM1S_eq]; omega
  have hLHS1 : 775 * r_ * WR * W * (930 * (M₁ - 1)) < 775 * r_ * WR * W * M1S :=
    Nat.mul_lt_mul_of_pos_left hM1_lt hpos_core
  have hLHS2 : 775 * r_ * WR * W * M1S ≤ A * M1S :=
    Nat.mul_le_mul_right M1S (Nat.mul_le_mul_right W (Nat.mul_le_mul_left (775 * r_) hwr_le))
  have hfl : 775 * r_ * WR * W * (930 * (M₁ - 1)) = 1385281500 * (r_ * wg * w * (M₁ - 1)) := by
    rw [hWR_eq, hW_eq]; grind
  have hfr : 2 * (775 * s_in) * d * (d * M1S - 930 * W) = 1385281500 * (s_in * dm * rem) := by
    have hd930 : d * M1S - 930 * W = 28830 * rem := by
      rw [hd_eq, hW_eq, hM1S_eq]
      dsimp only [rem]
      rw [Nat.mul_sub_left_distrib]
      have h1 : 28830 * (M₁ * dm) = 31 * dm * (930 * M₁) := by grind
      have h2 : 28830 * w = 930 * (31 * w) := by grind
      omega
    rw [hd930, hd_eq]; grind
  exact Nat.lt_of_mul_lt_mul_left (by omega : 1385281500 * (r_ * wg * w * (M₁ - 1)) < 1385281500 * (s_in * dm * rem))

theorem subcase_3c_edge_bound
    (k p Δ_t e₃ t s ℓ g M m₀ : Nat)
    (hk1 : 1 ≤ k) (hp : 119 * k ≤ 10 * p)
    (ht_dt : t + Δ_t = 2 * k) (ht2 : 2 ≤ t)
    (hs_dt_e3 : s + Δ_t + e₃ = 3 * k) (hℓ : ℓ = t + s)
    (hg1 : 2 * g ≤ p - ℓ) (hg2 : p - ℓ ≤ 2 * g + 1)
    (hgM : g < M) (hMℓ : M < ℓ)
    (hm0t : m₀ < t) (h3m0 : 3 * m₀ + M < 4 * t + Δ_t) :
    let r := ℓ - M
    let w := p - M
    let M₁ := M - m₀
    let t₀ := t - M₁
    let s_in := s - 3 * t₀
    3 ≤ M₁ ∧ t₀ ≤ m₀ ∧ t₀ ≤ t - Δ_t ∧ r ≤ s_in ∧ s ≤ w - g - 1 ∧
    w < M₁ * (p - 2 * M) ∧
    (r - 1) * (w - g - 1) * w * (M₁ - 1) < s_in * (p - 2 * M) * (M₁ * (p - 2 * M) - w) := by
  intro r w M₁ t₀ s_in
  have hℓ_5k : ℓ + 2 * Δ_t + e₃ = 5 * k := by omega
  have hℓ_lt_p : ℓ < p := by omega
  have h2M_lt_p : 2 * M < p := by omega
  have hw_pos : 1 ≤ w := by dsimp only [w]; omega
  have hM_ge : p - ℓ + 1 ≤ 2 * M := by omega
  -- Convert all `Nat` subtractions into addition equations so `omega` never splits `2^k`
  let r_ := r - 1
  let v := 2 * M - (p - ℓ + 1)
  let zp := 10 * p - 119 * k
  let z := 5 * zp + 238 * Δ_t + 119 * e₃
  let dm := p - 2 * M
  let wg := w - g - 1
  have hr_eq : r = r_ + 1 := by dsimp only [r_, r]; omega
  have hℓ_eq : ℓ = M + r_ + 1 := by dsimp only [r_, r]; omega
  have hv_eq : ℓ + 2 * M = p + 1 + v := by dsimp only [v]; omega
  have hzp_eq : 10 * p = 119 * k + zp := by dsimp only [zp]; omega
  have hdm_eq : p = 2 * M + dm := by dsimp only [dm]; omega
  have hw_eq : p = M + w := by dsimp only [w]; omega
  have hM_split : M = m₀ + M₁ := by dsimp only [M₁]; omega
  have h31k : 31 * k = 10 * v + 20 * r_ + 60 * Δ_t + 30 * e₃ + zp + 30 := by
    omega
  let d := 31 * dm
  let W := 31 * w
  let WR := 62 * wg
  let M1S := 930 * M₁
  have hd_eq : d = 100 * r_ + 19 * v + z + 119 := by
    have h1 : 10 * d = 310 * dm := by dsimp only [d]; omega
    have h2 : 310 * dm = 1000 * r_ + 190 * v + 50 * zp + 2380 * Δ_t + 1190 * e₃ + 1190 := by
      omega
    dsimp only [z]; omega
  have hW_eq : W = 169 * r_ + 69 * v + 2 * z + 238 := by
    have h1 : 10 * W = 310 * w := by dsimp only [W]; omega
    have h2 : 310 * w = 1690 * r_ + 690 * v + 100 * zp + 4760 * Δ_t + 2380 * e₃ + 2380 := by
      omega
    dsimp only [z]; omega
  have hwg_le : 2 * wg ≤ p + ℓ - 2 * M - 1 := by
    dsimp only [wg, w]
    omega
  have hWR_le : WR ≤ 200 * r_ + 69 * v + 2 * z + 238 := by
    have h1 : 62 * wg ≤ 31 * (p + ℓ - 2 * M - 1) := by omega
    have h2 : 10 * (31 * (p + ℓ - 2 * M - 1)) = 2000 * r_ + 690 * v + 100 * zp + 4760 * Δ_t + 2380 * e₃ + 2380 := by
      have hpℓ : p + ℓ ≥ 2 * M + 1 := by omega
      omega
    dsimp only [WR, z]; omega
  have hs_le_wg : s ≤ wg := by
    have h1 : 2 * s ≤ p - ℓ := by omega
    dsimp only [wg, w]; omega
  have h3M1 : 4 * M + 1 ≤ 4 * t + Δ_t + 3 * M₁ := by
    omega
  have hM1_lb : 1160 * r_ + 1200 * v + 19 * z + 2670 ≤ M1S := by
    have h4M_sub : 310 * (4 * M + 1) =
        310 * (4 * t + Δ_t) + (1160 * r_ + 1200 * v + 19 * z + 2670 + 1128 * Δ_t + 99 * e₃ + 25 * zp) := by
      dsimp only [z]
      omega
    have h310 : 310 * (3 * M₁) = M1S := by dsimp only [M1S]; omega
    omega
  have hM1_ge3 : 3 ≤ M₁ := by dsimp only [M1S] at hM1_lb; omega
  have ht_le_M : t ≤ M := by
    have h4 : 4 * t + Δ_t < 4 * M + 1 := by
      have : 310 * (4 * t + Δ_t) < 310 * (4 * M + 1) := by
        have h1 : 310 * (4 * M + 1) =
            310 * (4 * t + Δ_t) + (1160 * r_ + 1200 * v + 19 * (5 * zp + 238 * Δ_t + 119 * e₃) + 2670 + 1128 * Δ_t + 99 * e₃ + 25 * zp) := by
          omega
        omega
      omega
    omega
  have hdt_le_M1 : Δ_t ≤ M₁ := by
    have h1 : 310 * (3 * Δ_t) ≤ 310 * (3 * M₁) := by
      dsimp only [M1S] at hM1_lb
      omega
    omega
  have ht0_le_m0 : t₀ ≤ m₀ := by dsimp only [t₀]; omega
  have ht0_le_tdt : t₀ ≤ t - Δ_t := by dsimp only [t₀]; omega
  have hs_in_ge_r : r ≤ s_in := by
    by_cases htm : t ≤ M₁
    · have ht00 : t₀ = 0 := by dsimp only [t₀]; omega
      have : s_in = s := by dsimp only [s_in]; rw [ht00]; omega
      omega
    · have hs_in_lb : s + 4 * M + 1 ≤ 7 * t + Δ_t + s_in := by
        dsimp only [s_in, t₀]; omega
      have h1 : 775 * (s + 4 * M + 1 - 7 * t - Δ_t) =
          1400 * r_ + 750 * v + 12 * z + 2250 + (8319 * Δ_t + 1447 * e₃ + 1500 * v + 165 * zp + 2175) := by
        have hp_le : 7 * t + Δ_t ≤ s + 4 * M + 1 := by omega
        dsimp only [z]
        omega
      have h2 : 775 * r = 775 * r_ + 775 := by rw [hr_eq]; omega
      omega
  have hS0 := poly_S0_gt_w r_ v z
  have hS0' : 930 * W < d * M1S := by
    dsimp only at hS0
    have : 930 * W < (1160 * r_ + 1200 * v + 19 * z + 2670) * d := by
      rw [hd_eq, hW_eq, Nat.mul_comm] at *
      exact hS0
    have hmul : (1160 * r_ + 1200 * v + 19 * z + 2670) * d ≤ M1S * d :=
      Nat.mul_le_mul_right d hM1_lb
    rw [Nat.mul_comm d M1S]
    omega
  have hw_lt : w < M₁ * dm := by
    have hprod : 28830 * w < 28830 * (M₁ * dm) := by
      have hl : 930 * W = 28830 * w := by dsimp only [W]; grind
      have hr : d * M1S = 28830 * (M₁ * dm) := by dsimp only [d, M1S]; grind
      omega
    exact Nat.lt_of_mul_lt_mul_left hprod
  refine ⟨hM1_ge3, ht0_le_m0, ht0_le_tdt, hs_in_ge_r, hs_le_wg, hw_lt, ?_⟩
  by_cases hr0 : r_ = 0
  · rw [show r - 1 = 0 from hr0, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    have h1 : 1 ≤ s_in := by omega
    have h2 : 1 ≤ dm := by omega
    have h3 : 1 ≤ M₁ * dm - w := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  · by_cases hwg0 : wg = 0
    · change (r - 1) * wg * w * (M₁ - 1) < s_in * dm * (M₁ * dm - w)
      rw [hwg0, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
      have h1 : 1 ≤ s_in := by omega
      have h2 : 1 ≤ dm := by omega
      have h3 : 1 ≤ M₁ * dm - w := by omega
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    · have hmono := subcase_3c_mono r_ wg w M₁ s_in dm d W WR M1S
      by_cases htm1 : t ≤ M₁
      · -- Case I: `t ≤ M₁`, `t₀ = 0`, `s_in = s`, `r_ ≥ 1`
        have ht0_zero : t₀ = 0 := by dsimp only [t₀]; omega
        have hsin_eq : s_in = s := by dsimp only [s_in]; rw [ht0_zero]; omega
        have hr_ge1 : 1 ≤ r_ := by omega
        let rx := r_ - 1
        have hrx : rx + 1 = r_ := by omega
        have hs_lb : 1500 * r_ + 750 * v + 12 * z + 2250 ≤ 775 * s_in := by
          have h1 : 775 * s = 1500 * r_ + 750 * v + 12 * z + 2250 + (869 * Δ_t + 47 * e₃ + 15 * zp) := by
            dsimp only [z]; omega
          rw [hsin_eq]; omega
        have hAI := poly_A_I rx v z
        have hPI := poly_P_I rx v z
        dsimp only at hAI hPI
        rw [hrx] at hAI hPI
        rw [← hd_eq, ← hW_eq] at hAI hPI
        exact hmono (1500 * r_ + 750 * v + 12 * z + 2250)
          (200 * r_ + 69 * v + 2 * z + 238)
          (1160 * r_ + 1200 * v + 19 * z + 2670)
          (by omega) (by omega) hw_pos rfl rfl rfl rfl (by omega) hw_lt
          hAI hPI hs_lb hWR_le hM1_lb
      · -- Case II: `M₁ < t`, `r_ ≥ 22`
        have hM1_lt_t : M₁ < t := by omega
        have h4M_le : 4 * M + 4 ≤ 7 * t + Δ_t := by omega
        have hr_ge22 : 22 ≤ r_ := by
          have hdiff : 310 * (4 * M + 4) ≤ 310 * (7 * t + Δ_t) := by omega
          have h1 : 310 * (7 * t + Δ_t) + 1800 + 600 * v + 60 * zp + 2980 * Δ_t + 560 * e₃ =
              310 * (4 * M + 4) + 40 * r_ := by
            omega
          omega
        let rx := r_ - 22
        have hrx : rx + 22 = r_ := by omega
        have hs_lb : 1400 * r_ + 750 * v + 12 * z + 2250 ≤ 775 * s_in := by
          have h1 : s + 4 * M + 1 ≤ 7 * t + Δ_t + s_in := by
            dsimp only [s_in, t₀]; omega
          have h2 : 775 * (s + 4 * M + 1 - 7 * t - Δ_t) =
              1400 * r_ + 750 * v + 12 * z + 2250 + (8319 * Δ_t + 1447 * e₃ + 1500 * v + 165 * zp + 2175) := by
            have hp_le : 7 * t + Δ_t ≤ s + 4 * M + 1 := by omega
            dsimp only [z]; omega
          omega
        have hAII := poly_A_II rx v z
        have hPII := poly_P_II rx v z
        dsimp only at hAII hPII
        rw [hrx] at hAII hPII
        rw [← hd_eq, ← hW_eq] at hAII hPII
        exact hmono (1400 * r_ + 750 * v + 12 * z + 2250)
          (200 * r_ + 69 * v + 2 * z + 238)
          (1160 * r_ + 1200 * v + 19 * z + 2670)
          (by omega) (by omega) hw_pos rfl rfl rfl rfl (by omega) hw_lt
          hAII hPII hs_lb hWR_le hM1_lb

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

theorem embed_of_Ilow_covered {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (_htf : R.IsTriangleFree)
    (I : List (Fin p)) (hI : R.IsIndep I) (hp_pos : 0 < p) (hMlt : I.length < ℓ)
    (g : Nat) (hg : ℓ + 2 * g ≤ p)
    (W : List (Fin p)) (hW_nd : W.Nodup) (hW_len : W.length = p - I.length)
    (hW_nI : ∀ y ∈ W, y ∉ I)
    (I_low : List (Fin p)) (hIlow_prop : ∀ x ∈ I_low, x ∈ I ∧ R.deg x ≤ g)
    (φV3 : List (Fin ℓ × Fin p))
    (hV3_len : φV3.length = (coreV3 H).length)
    (hV3_1 : (φV3.map Prod.fst).Nodup) (hV3_2 : (φV3.map Prod.snd).Nodup)
    (hV3_mem : ∀ q ∈ φV3, q.1 ∈ coreV3 H ∧ q.2 ∈ I)
    (S_good : List (Fin ℓ)) (hSgood_nd : S_good.Nodup)
    (hSgood_sub : ∀ u ∈ S_good, u ∈ coreS2 H)
    (hSgood_len : ℓ - I.length ≤ S_good.length)
    (hgood_low : ∀ u ∈ S_good, ∀ q ∈ φV3,
      (q.1 = s2Nbr1 H (by have := hmc.1; omega) u ∨
       q.1 = s2Nbr2 H (by have := hmc.1; omega) u) → q.2 ∈ I_low) :
    H.EmbedsInCompl R := by
  have hℓ_pos : 0 < ℓ := by have := hmc.1; omega
  let dP : Fin p := ⟨0, hp_pos⟩
  let r := ℓ - I.length
  let E : Fin ℓ → Fin p → Bool := fun u y =>
    !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
    !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
  have hV₃_cov : ∀ v ∈ coreV3 H, ∃ q ∈ φV3, q.1 = v := by
    intro v hv
    apply Classical.byContradiction
    intro hno
    have hsub := length_le_of_nodup_subset (φV3.map Prod.fst) ((coreV3 H).erase v) hV3_1 (fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact mem_erase_of_ne (hV3_mem q hq).1 (fun heq => hno ⟨q, hq, heq⟩))
    have her := length_erase_of_mem hv
    have hlen : (φV3.map Prod.fst).length = φV3.length := by simp
    omega
  have hdeg_ge : ∀ u ∈ S_good, r ≤ (W.filter fun y => E u y).length := by
    intro u hu
    have huS2 := hSgood_sub u hu
    have hnbr := s2Nbr_props H hmc hℓ_pos u huS2
    rcases hV₃_cov (s2Nbr1 H hℓ_pos u) hnbr.2.2.2.1 with ⟨q1, hq1, hq1eq⟩
    rcases hV₃_cov (s2Nbr2 H hℓ_pos u) hnbr.2.2.2.2.1 with ⟨q2, hq2, hq2eq⟩
    have hq1_low := (hIlow_prop _ (hgood_low u hu q1 hq1 (Or.inl hq1eq))).2
    have hq2_low := (hIlow_prop _ (hgood_low u hu q2 hq2 (Or.inr hq2eq))).2
    have hl1 : lookupPair dP φV3 (s2Nbr1 H hℓ_pos u) = q1.2 := by
      rw [← hq1eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q1 hq1
    have hl2 : lookupPair dP φV3 (s2Nbr2 H hℓ_pos u) = q2.2 := by
      rw [← hq2eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q2 hq2
    have hpart := filter_and_not_length_ge W
      (fun y => R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y)
      (fun y => R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
    have hb1 : (W.filter fun y => R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y).length ≤ g := by
      rw [hl1]
      calc (W.filter fun y => R.adj q1.2 y).length
          ≤ R.deg q1.2 := length_le_of_nodup_subset _ _ (hW_nd.filter _)
            (fun y hy => List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)
        _ ≤ g := hq1_low
    have hb2 : (W.filter fun y => R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y).length ≤ g := by
      rw [hl2]
      calc (W.filter fun y => R.adj q2.2 y).length
          ≤ R.deg q2.2 := length_le_of_nodup_subset _ _ (hW_nd.filter _)
            (fun y hy => List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)
        _ ≤ g := hq2_low
    dsimp only [E]
    omega
  rcases greedy_matching_of_deg_ge E r S_good W hSgood_nd hW_nd hSgood_len hdeg_ge with
    ⟨Mat, hMat_len, hMat_1, hMat_2, hMat_mem⟩
  refine embed_core_from_matching H R hmc I hI hp_pos hMlt φV3 hV3_len hV3_1 hV3_2 hV3_mem
    Mat hMat_len hMat_1 hMat_2 (fun q hq => ⟨hSgood_sub q.1 (hMat_mem q hq).1, hW_nI q.2 (hMat_mem q hq).2.1⟩) ?_
  intro q hq q1 hq1 q2 hq2 hq1eq hq2eq
  have he := (hMat_mem q hq).2.2
  dsimp only [E] at he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
  have hl1 : lookupPair dP φV3 (s2Nbr1 H hℓ_pos q.1) = q1.2 := by
    rw [← hq1eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q1 hq1
  have hl2 : lookupPair dP φV3 (s2Nbr2 H hℓ_pos q.1) = q2.2 := by
    rw [← hq2eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q2 hq2
  rw [hl1, hl2] at he
  exact ⟨he.1, he.2⟩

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

theorem core_embeds_of_10p_ge_119k {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (htf : R.IsTriangleFree) (hp : 119 * k ≤ 10 * p) :
    H.EmbedsInCompl R := by
  rcases R.exists_maxIndep with ⟨I, hI, hImax⟩
  by_cases hMge : ℓ ≤ I.length
  · exact embeds_of_indep_ge H R I hI hMge
  · have hMlt : I.length < ℓ := by omega
    by_cases hCase2 : 2 * I.length ≤ p - ℓ
    · exact embed_core_case2 H R hmc htf hp I hI hImax hCase2
    · -- Case 3: `g < M < ℓ` where `g = (p - ℓ) / 2`
      let S₂ := coreS2 H
      let V₃ := coreV3 H
      let s := S₂.length
      let t := V₃.length
      let Δ_t := coreDelta H
      let e₃ := coreE3 H
      rcases core_params H hmc with ⟨hS₂_nd, hV₃_nd, hts, ht2, ht_dt, he_eq, hs_dt_e3, h5k⟩
      have hp_pos : 0 < p := by have := hmc.2.1; omega
      have hℓ_pos : 0 < ℓ := by have := hmc.1; omega
      let dP : Fin p := ⟨0, hp_pos⟩
      let M := I.length
      let g := (p - ℓ) / 2
      have hg1 : 2 * g ≤ p - ℓ := by omega
      have hg2 : p - ℓ ≤ 2 * g + 1 := by omega
      have hg_full : ℓ + 2 * g ≤ p := by omega
      have hgM : g < M := by omega
      have hr_pos : 1 ≤ ℓ - M := by omega
      let r := ℓ - M
      let W := (List.finRange p).filter fun y => !(y ∈ I)
      have hW_nd : W.Nodup := (List.nodup_finRange p).filter _
      have hW_len : W.length = p - M := by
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
        dsimp only [M]; omega
      have hW_nI : ∀ y ∈ W, y ∉ I := fun y hy => by
        simp only [W, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
        exact hy.2
      let I_low := I.filter fun x => decide (R.deg x ≤ g)
      let I_high := I.filter fun x => decide (g < R.deg x)
      have hIlow_nd : I_low.Nodup := hI.1.filter _
      have hIhigh_nd : I_high.Nodup := hI.1.filter _
      have hI_split : I_low.length + I_high.length = M := by
        have hpart := filter_add_filter_not I (fun x => decide (R.deg x ≤ g))
        have h2 : I_high.length = (I.filter fun x => !(decide (R.deg x ≤ g))).length :=
          filter_length_congr I _ _ (fun x _ => by
            by_cases hx : R.deg x ≤ g <;> simp [hx] <;> omega)
        dsimp only [M, I_low]; omega
      have hIlow_prop : ∀ x ∈ I_low, x ∈ I ∧ R.deg x ≤ g := fun x hx => by
        simp only [I_low, List.mem_filter, decide_eq_true_eq] at hx
        exact hx
      have hIhigh_prop : ∀ x ∈ I_high, x ∈ I ∧ g + 1 ≤ R.deg x := fun x hx => by
        simp only [I_high, List.mem_filter, decide_eq_true_eq] at hx
        exact ⟨hx.1, hx.2⟩
      let m₀ := I_low.length
      by_cases h3a : t ≤ m₀
      · -- Subcase 3a: `t ≤ m₀`
        rcases fin_inject_of_card_le V₃ I_low hV₃_nd hIlow_nd h3a with
          ⟨φV3, hV3_len, hV3_1, hV3_2, hV3_mem, _⟩
        have hS2_ge_r : r ≤ S₂.length := by
          have : t ≤ M := by omega
          change r ≤ (coreS2 H).length
          have hts' : (coreV3 H).length + (coreS2 H).length = ℓ := hts
          dsimp only [r, M, t] at *
          omega
        exact embed_of_Ilow_covered H R hmc htf I hI hp_pos hMlt g hg_full W hW_nd hW_len hW_nI
          I_low hIlow_prop φV3 hV3_len hV3_1 hV3_2
          (fun q hq => ⟨(hV3_mem q hq).1, (hIlow_prop q.2 (hV3_mem q hq).2).1⟩)
          S₂ hS₂_nd (fun _ h => h) hS2_ge_r
          (fun _ _ q hq _ => (hV3_mem q hq).2)
      · have hm0t : m₀ < t := by omega
        by_cases h3b : 4 * t + Δ_t ≤ 3 * m₀ + M
        · -- Subcase 3b: `m₀ < t` and `4t + Δ_t ≤ 3m₀ + M`
          have ht_lt_M : t < M := by omega
          let H_low := V₃.take m₀
          let H_high := V₃.drop m₀
          have hV3_app : H_low ++ H_high = V₃ := List.take_append_drop m₀ V₃
          have hnd_app : (H_low ++ H_high).Nodup := hV3_app.symm ▸ hV₃_nd
          have hnd_sp := List.nodup_append.mp hnd_app
          have hHlow_nd : H_low.Nodup := hnd_sp.1
          have hHhigh_nd : H_high.Nodup := hnd_sp.2.1
          have hH_disj : ∀ a ∈ H_low, ∀ b ∈ H_high, a ≠ b := hnd_sp.2.2
          have hHlow_len : H_low.length = m₀ := List.length_take_of_le (by omega)
          have hHhigh_len : H_high.length = t - m₀ := List.length_drop
          have hHlow_sub : ∀ v ∈ H_low, v ∈ V₃ := fun v hv => hV3_app ▸ List.mem_append_left _ hv
          have hHhigh_sub : ∀ v ∈ H_high, v ∈ V₃ := fun v hv => hV3_app ▸ List.mem_append_right _ hv
          have hHhigh_le : H_high.length ≤ I_high.length := by omega
          rcases fin_inject_of_card_le H_low I_low hHlow_nd hIlow_nd (by omega) with
            ⟨φ_low, hlow_len, hlow1, hlow2, hlow_mem, _⟩
          rcases fin_inject_of_card_le H_high I_high hHhigh_nd hIhigh_nd hHhigh_le with
            ⟨φ_high, hhigh_len, hhigh1, hhigh2, hhigh_mem, _⟩
          let φV3 := φ_low ++ φ_high
          have hV3_len : φV3.length = V₃.length := by
            dsimp only [φV3]; rw [List.length_append, hlow_len, hhigh_len, hHlow_len, hHhigh_len]
            dsimp only [t]; omega
          have hV3_1 : (φV3.map Prod.fst).Nodup := by
            dsimp only [φV3]; rw [List.map_append, List.nodup_append]
            refine ⟨hlow1, hhigh1, fun a ha b hb heq => ?_⟩
            rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
            rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
            exact hH_disj p1.1 (hlow_mem p1 hp1).1 p2.1 (hhigh_mem p2 hp2).1 heq
          have hV3_2 : (φV3.map Prod.snd).Nodup := by
            dsimp only [φV3]; rw [List.map_append, List.nodup_append]
            refine ⟨hlow2, hhigh2, fun a ha b hb heq => ?_⟩
            rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
            rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
            have h1 := (hIlow_prop p1.2 (hlow_mem p1 hp1).2).2
            have h2 := (hIhigh_prop p2.2 (hhigh_mem p2 hp2).2).2
            rw [heq] at h1; omega
          have hV3_mem : ∀ q ∈ φV3, q.1 ∈ V₃ ∧ q.2 ∈ I := fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · exact ⟨hHlow_sub q.1 (hlow_mem q h1).1, (hIlow_prop q.2 (hlow_mem q h1).2).1⟩
            · exact ⟨hHhigh_sub q.1 (hhigh_mem q h2).1, (hIhigh_prop q.2 (hhigh_mem q h2).2).1⟩
          let S_good := S₂.filter fun u =>
            decide (s2Nbr1 H hℓ_pos u ∈ H_low) && decide (s2Nbr2 H hℓ_pos u ∈ H_low)
          have hpart_H : ∀ v ∈ coreV3 H, v ∈ H_high ∨ v ∈ H_low := fun v hv => by
            have hv' : v ∈ V₃ := hv
            rw [← hV3_app] at hv'
            rcases List.mem_append.mp hv' with hl | hh
            · exact Or.inr hl
            · exact Or.inl hh
          have hS_cnt := s2_filter_not_adj_length_ge H hmc hℓ_pos H_high H_low hpart_H
          have hHhigh_deg : (H_high.map H.deg).sum ≤ 3 * (t - m₀) + Δ_t := by
            have h1 : (H_high.map H.deg).sum = 3 * H_high.length + (H_high.map fun v => H.deg v - 3).sum := by
              have hm : H_high.map H.deg = H_high.map fun v => 3 + (H.deg v - 3) := by
                apply List.map_congr_left; intro v hv
                have hv3 := hHhigh_sub v hv
                simp only [V₃, coreV3, List.mem_filter, decide_eq_true_eq] at hv3
                omega
              rw [hm, sum_map_add, sum_map_const]; omega
            have h2 : (H_high.map fun v => H.deg v - 3).sum ≤ Δ_t :=
              nodup_sublist_sum_le (fun v => H.deg v - 3) H_high V₃ hHhigh_nd hHhigh_sub
            omega
          have hSgood_len : r ≤ S_good.length := by
            have hts' : t + s = ℓ := hts
            change (coreS2 H).length ≤ S_good.length + (H_high.map H.deg).sum at hS_cnt
            dsimp only [r, s, S₂] at *
            omega
          refine embed_of_Ilow_covered H R hmc htf I hI hp_pos hMlt g hg_full W hW_nd hW_len hW_nI
            I_low hIlow_prop φV3 hV3_len hV3_1 hV3_2 hV3_mem S_good (hS₂_nd.filter _)
            (fun u hu => (List.mem_filter.mp hu).1) hSgood_len ?_
          intro u hu q hq hqeq
          have hu' := (List.mem_filter.mp hu).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'
          have hqHlow : q.1 ∈ H_low := by
            rcases hqeq with h1 | h2
            · rw [h1]; exact hu'.1
            · rw [h2]; exact hu'.2
          rcases List.mem_append.mp hq with h1 | h2
          · exact (hlow_mem q h1).2
          · exfalso; exact hH_disj q.1 hqHlow q.1 (hhigh_mem q h2).1 rfl
        · -- Subcase 3c: `m₀ < t` and `3 * m₀ + M < 4 * t + Δ_t`
          have h3m0 : 3 * m₀ + M < 4 * t + Δ_t := by omega
          let M₁ := I_high.length
          have hM1_eq : M₁ = M - m₀ := by dsimp only [M₁]; omega
          let t₀ := t - M₁
          let s_in := s - 3 * t₀
          rcases subcase_3c_edge_bound k p Δ_t e₃ t s ℓ g M m₀ hmc.2.1 hp ht_dt ht2 hs_dt_e3
              hts.symm hg1 hg2 hgM hMlt hm0t (by omega) with
            ⟨hM1_ge3, ht0_le_m0, ht0_le_tdt, hs_in_ge_r, hs_le_wg, hw_lt, hpoly⟩
          rw [← hM1_eq] at hM1_ge3 ht0_le_m0 ht0_le_tdt hs_in_ge_r hw_lt hpoly
          let V₃_deg3 := V₃.filter fun v => decide (H.deg v = 3)
          let V₃_ge4 := V₃.filter fun v => !(decide (H.deg v = 3))
          have hV3_deg3_ge : t - Δ_t ≤ V₃_deg3.length := by
            have hpart := filter_add_filter_not V₃ (fun v => decide (H.deg v = 3))
            have hge4 : V₃_ge4.length ≤ Δ_t := by
              have h1 : V₃_ge4.length ≤ (V₃_ge4.map fun v => H.deg v - 3).sum := by
                have := const_le_sum_map V₃_ge4 (fun v => H.deg v - 3) 1 (fun v hv => by
                  simp only [V₃_ge4, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
                    V₃, coreV3, decide_eq_true_eq] at hv
                  omega)
                omega
              have h2 : (V₃_ge4.map fun v => H.deg v - 3).sum ≤ Δ_t :=
                nodup_sublist_sum_le (fun v => H.deg v - 3) V₃_ge4 V₃ (hV₃_nd.filter _)
                  (fun v hv => (List.mem_filter.mp hv).1)
              omega
            dsimp only [t, V₃_deg3, V₃_ge4] at *; omega
          let H₀ := V₃_deg3.take t₀
          have hH0_len : H₀.length = t₀ := List.length_take_of_le (by omega)
          have hH0_nd : H₀.Nodup := by
            have hnd_deg3 : (H₀ ++ V₃_deg3.drop t₀).Nodup := by
              dsimp only [H₀]; rw [List.take_append_drop]; exact hV₃_nd.filter _
            exact (List.nodup_append.mp hnd_deg3).1
          have hH0_sub_deg3 : ∀ v ∈ H₀, v ∈ V₃_deg3 := fun v hv =>
            (List.take_append_drop t₀ V₃_deg3) ▸ List.mem_append_left _ hv
          have hH0_sub_V3 : ∀ v ∈ H₀, v ∈ V₃ := fun v hv =>
            (List.mem_filter.mp (hH0_sub_deg3 v hv)).1
          let H₁ := V₃.filter fun v => !(v ∈ H₀)
          have hH1_nd : H₁.Nodup := hV₃_nd.filter _
          have hH1_len : H₁.length = t - t₀ := by
            have hpart := filter_add_filter_not V₃ (fun v => decide (v ∈ H₀))
            have heq1 : (V₃.filter fun v => decide (v ∈ H₀)).length = H₀.length := by
              have ha : (V₃.filter fun v => decide (v ∈ H₀)).length ≤ H₀.length :=
                length_le_of_nodup_subset _ _ (hV₃_nd.filter _) (fun v hv => by
                  simp only [List.mem_filter, decide_eq_true_eq] at hv; exact hv.2)
              have hb : H₀.length ≤ (V₃.filter fun v => decide (v ∈ H₀)).length :=
                length_le_of_nodup_subset _ _ hH0_nd (fun v hv =>
                  List.mem_filter.mpr ⟨hH0_sub_V3 v hv, by simp [hv]⟩)
              omega
            have heq2 : H₁.length = (V₃.filter fun v => !(decide (v ∈ H₀))).length :=
              filter_length_congr V₃ _ _ (fun v _ => by simp)
            dsimp only [t]; omega
          let t₁ := t - t₀
          have ht1_ge2 : 2 ≤ t₁ := by dsimp only [t₁, t₀]; omega
          have ht1_le_M1 : t₁ ≤ M₁ := by dsimp only [t₁, t₀]; omega
          let S_in := S₂.filter fun u =>
            decide (s2Nbr1 H hℓ_pos u ∈ H₁) && decide (s2Nbr2 H hℓ_pos u ∈ H₁)
          have hSin_nd : S_in.Nodup := hS₂_nd.filter _
          have hpart_H01 : ∀ v ∈ coreV3 H, v ∈ H₀ ∨ v ∈ H₁ := fun v hv => by
            by_cases hv0 : v ∈ H₀
            · exact Or.inl hv0
            · exact Or.inr (List.mem_filter.mpr ⟨hv, by simp [hv0]⟩)
          have hSin_cnt := s2_filter_not_adj_length_ge H hmc hℓ_pos H₀ H₁ hpart_H01
          have hH0_deg : (H₀.map H.deg).sum = 3 * t₀ := by
            have hm : H₀.map H.deg = H₀.map fun _ => 3 := by
              apply List.map_congr_left; intro v hv
              have hv3 := hH0_sub_deg3 v hv
              simp only [V₃_deg3, List.mem_filter, decide_eq_true_eq] at hv3
              exact hv3.2
            rw [hm, sum_map_const, hH0_len]; omega
          have hSin_ge : s_in ≤ S_in.length := by
            dsimp only [s_in, S_in, S₂, s] at *; omega
          have hSin_le_s : S_in.length ≤ s :=
            length_le_of_nodup_subset S_in S₂ hSin_nd (fun u hu => (List.mem_filter.mp hu).1)
          have hSin_ge_r : r ≤ S_in.length := by omega
          rcases fin_inject_of_card_le H₀ I_low hH0_nd hIlow_nd (by omega) with
            ⟨φ₀, hφ0_len, hφ0_1, hφ0_2, hφ0_mem, _⟩
          let wfn : Fin p → Fin p → Nat := fun a b =>
            (W.filter fun y => !(R.adj a y) && !(R.adj b y)).length
          let S_pairs := S_in.map fun u => (posIn H₁ (s2Nbr1 H hℓ_pos u), posIn H₁ (s2Nbr2 H hℓ_pos u))
          have hSpairs_len : S_pairs.length = S_in.length := by simp [S_pairs]
          have hSpairs_in : ∀ q ∈ S_pairs, q.1 < t₁ ∧ q.2 < t₁ ∧ q.1 ≠ q.2 := by
            intro q hq
            rcases List.mem_map.mp hq with ⟨u, hu, rfl⟩
            have hu' := List.mem_filter.mp hu
            have huS2 := hu'.1
            have hn_in : s2Nbr1 H hℓ_pos u ∈ H₁ ∧ s2Nbr2 H hℓ_pos u ∈ H₁ := by
              have hboth := hu'.2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
              exact hboth
            have hnbr := s2Nbr_props H hmc hℓ_pos u huS2
            have hH1_t1 : H₁.length = t₁ := hH1_len
            have hlt1 : posIn H₁ (s2Nbr1 H hℓ_pos u) < t₁ := by
              rw [← hH1_t1]; exact posIn_lt H₁ _ hn_in.1
            have hlt2 : posIn H₁ (s2Nbr2 H hℓ_pos u) < t₁ := by
              rw [← hH1_t1]; exact posIn_lt H₁ _ hn_in.2
            have hne : posIn H₁ (s2Nbr1 H hℓ_pos u) ≠ posIn H₁ (s2Nbr2 H hℓ_pos u) := fun heq => by
              have h1 := listAt_posIn ⟨0, hℓ_pos⟩ H₁ _ hn_in.1
              have h2 := listAt_posIn ⟨0, hℓ_pos⟩ H₁ _ hn_in.2
              rw [heq] at h1
              exact hnbr.2.2.1 (h1.symm.trans h2)
            exact ⟨hlt1, hlt2, hne⟩
          rcases exists_kTuple_pair_sum_ge t₁ M₁ ht1_ge2 ht1_le_M1 I_high hIhigh_nd rfl
              S_pairs hSpairs_in wfn dP with
            ⟨L, hL_mem, hL_avg⟩
          have hL_props := mem_kTuples_props t₁ I_high hIhigh_nd L hL_mem
          have hw_le_cs : W.length ≤ I_high.length * (p - 2 * M) := by
            rw [hW_len]; change p - M ≤ M₁ * (p - 2 * M); omega
          have hcs := cauchy_schwarz_wfn_total R W I_high hIhigh_nd (p - 2 * M) hw_le_cs
            (fun a ha => by
              have haI := (hIhigh_prop a ha).1
              have hRdeg : R.deg a ≤ M := hImax _ (R.deg_le_indep_of_triangleFree htf a)
              have hpart := filter_add_filter_not W (fun y => R.adj a y)
              have hbad : (W.filter fun y => R.adj a y).length ≤ R.deg a :=
                length_le_of_nodup_subset _ _ (hW_nd.filter _) (fun y hy =>
                  List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)
              omega)
          dsimp only at hcs
          rw [hW_len] at hcs
          let w := p - M
          let totalW := (I_high.map fun a => ((I_high.erase a).map fun b => wfn a b).sum).sum
          let E_L := (S_pairs.map fun q => wfn (L.getD q.1 dP) (L.getD q.2 dP)).sum
          have hEL_gt : (r - 1) * (w - g - 1) < E_L := by
            have hpoly' : (r - 1) * (w - g - 1) * w * (M₁ - 1) <
                s_in * (p - 2 * M) * (M₁ * (p - 2 * M) - w) := hpoly
            have h1 : (r - 1) * (w - g - 1) * (w * M₁ * (M₁ - 1)) <
                s_in * (p - 2 * M) * (M₁ * (p - 2 * M) - w) * M₁ := by
              have hm1_pos : 0 < M₁ := by omega
              have hpm := Nat.mul_lt_mul_of_pos_right hpoly' hm1_pos
              have hl : (r - 1) * (w - g - 1) * w * (M₁ - 1) * M₁ =
                  (r - 1) * (w - g - 1) * (w * M₁ * (M₁ - 1)) := by grind
              omega
            have h2 : s_in * (p - 2 * M) * (M₁ * (p - 2 * M) - w) * M₁ ≤
                S_in.length * (w * totalW) := by
              have ha : M₁ * (p - 2 * M) * (M₁ * (p - 2 * M) - w) ≤ w * totalW := hcs
              have hb : s_in * (M₁ * (p - 2 * M) * (M₁ * (p - 2 * M) - w)) ≤
                  S_in.length * (w * totalW) := Nat.mul_le_mul hSin_ge ha
              have hc : s_in * (p - 2 * M) * (M₁ * (p - 2 * M) - w) * M₁ =
                  s_in * (M₁ * (p - 2 * M) * (M₁ * (p - 2 * M) - w)) := by grind
              omega
            have h3 : S_in.length * (w * totalW) ≤ w * M₁ * (M₁ - 1) * E_L := by
              have havg' : S_in.length * totalW ≤ M₁ * (M₁ - 1) * E_L := by
                rw [← hSpairs_len]; exact hL_avg
              have hm := Nat.mul_le_mul_left w havg'
              have hl : w * (S_in.length * totalW) = S_in.length * (w * totalW) := by grind
              have hr : w * (M₁ * (M₁ - 1) * E_L) = w * M₁ * (M₁ - 1) * E_L := by grind
              omega
            have hcomb : (r - 1) * (w - g - 1) * (w * M₁ * (M₁ - 1)) < E_L * (w * M₁ * (M₁ - 1)) := by
              have hc : w * M₁ * (M₁ - 1) * E_L = E_L * (w * M₁ * (M₁ - 1)) := Nat.mul_comm _ _
              omega
            exact Nat.lt_of_mul_lt_mul_right hcomb
          let φ₁ := H₁.map fun v => (v, L.getD (posIn H₁ v) dP)
          have hφ1_len : φ₁.length = H₁.length := by simp [φ₁]
          have hφ1_1 : (φ₁.map Prod.fst).Nodup := by
            have : φ₁.map Prod.fst = H₁ := by
              dsimp only [φ₁]; rw [List.map_map]; exact List.map_id H₁
            rw [this]; exact hH1_nd
          have hφ1_2 : (φ₁.map Prod.snd).Nodup := by
            have hH1_t1 : H₁.length = t₁ := hH1_len
            have : ∀ K : List (Fin ℓ), K.Nodup → (∀ v ∈ K, v ∈ H₁) →
                (K.map fun v => L.getD (posIn H₁ v) dP).Nodup := by
              intro K hKnd hKsub
              induction K with
              | nil => simp
              | cons a as ih =>
                have hk := List.nodup_cons.mp hKnd
                refine List.nodup_cons.mpr ⟨?_, ih hk.2 (fun v hv => hKsub v (List.mem_cons_of_mem _ hv))⟩
                intro hm
                rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
                have haH1 := hKsub a List.mem_cons_self
                have hbH1 := hKsub b (List.mem_cons_of_mem _ hb)
                have hpa : posIn H₁ a < L.length := by rw [hL_props.1, ← hH1_t1]; exact posIn_lt H₁ a haH1
                have hpb : posIn H₁ b < L.length := by rw [hL_props.1, ← hH1_t1]; exact posIn_lt H₁ b hbH1
                dsimp only at hba
                rw [getD_eq_listAt dP L _ hpa, getD_eq_listAt dP L _ hpb] at hba
                have hpeq := listAt_inj dP L hL_props.2.1 _ _ hpb hpa hba
                have haeq := listAt_posIn ⟨0, hℓ_pos⟩ H₁ a haH1
                have hbeq := listAt_posIn ⟨0, hℓ_pos⟩ H₁ b hbH1
                rw [hpeq] at hbeq
                exact hk.1 ((hbeq.symm.trans haeq) ▸ hb)
            have hmap : φ₁.map Prod.snd = H₁.map fun v => L.getD (posIn H₁ v) dP := by
              simp [φ₁, List.map_map]
            rw [hmap]
            exact this H₁ hH1_nd (fun _ h => h)
          have hφ1_mem : ∀ q ∈ φ₁, q.1 ∈ H₁ ∧ q.2 ∈ I_high := fun q hq => by
            have hH1_t1 : H₁.length = t₁ := hH1_len
            rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
            have hpv : posIn H₁ v < L.length := by rw [hL_props.1, ← hH1_t1]; exact posIn_lt H₁ v hv
            rw [getD_eq_listAt dP L _ hpv]
            exact ⟨hv, hL_props.2.2 _ (listAt_mem dP L _ hpv)⟩
          let φV3 := φ₀ ++ φ₁
          have hV3_len : φV3.length = V₃.length := by
            dsimp only [φV3]; rw [List.length_append, hφ0_len, hφ1_len, hH0_len, hH1_len]
            dsimp only [t]; omega
          have hH0_H1_disj : ∀ a ∈ H₀, ∀ b ∈ H₁, a ≠ b := fun a ha b hb heq => by
            have hb' := (List.mem_filter.mp hb).2
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb'
            exact hb' (heq ▸ ha)
          have hV3_1 : (φV3.map Prod.fst).Nodup := by
            dsimp only [φV3]; rw [List.map_append, List.nodup_append]
            refine ⟨hφ0_1, hφ1_1, fun a ha b hb heq => ?_⟩
            rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
            rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
            exact hH0_H1_disj p1.1 (hφ0_mem p1 hp1).1 p2.1 (hφ1_mem p2 hp2).1 heq
          have hV3_2 : (φV3.map Prod.snd).Nodup := by
            dsimp only [φV3]; rw [List.map_append, List.nodup_append]
            refine ⟨hφ0_2, hφ1_2, fun a ha b hb heq => ?_⟩
            rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
            rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
            have h1 := (hIlow_prop p1.2 (hφ0_mem p1 hp1).2).2
            have h2 := (hIhigh_prop p2.2 (hφ1_mem p2 hp2).2).2
            rw [heq] at h1; omega
          have hV3_mem : ∀ q ∈ φV3, q.1 ∈ V₃ ∧ q.2 ∈ I := fun q hq => by
            rcases List.mem_append.mp hq with h0 | h1
            · exact ⟨hH0_sub_V3 q.1 (hφ0_mem q h0).1, (hIlow_prop q.2 (hφ0_mem q h0).2).1⟩
            · exact ⟨(List.mem_filter.mp (hφ1_mem q h1).1).1, (hIhigh_prop q.2 (hφ1_mem q h1).2).1⟩
          let E : Fin ℓ → Fin p → Bool := fun u y =>
            !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
            !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
          have hlookup_S_in : ∀ u ∈ S_in,
              lookupPair dP φV3 (s2Nbr1 H hℓ_pos u) = L.getD (posIn H₁ (s2Nbr1 H hℓ_pos u)) dP ∧
              lookupPair dP φV3 (s2Nbr2 H hℓ_pos u) = L.getD (posIn H₁ (s2Nbr2 H hℓ_pos u)) dP ∧
              L.getD (posIn H₁ (s2Nbr1 H hℓ_pos u)) dP ∈ I_high ∧
              L.getD (posIn H₁ (s2Nbr2 H hℓ_pos u)) dP ∈ I_high := by
            intro u hu
            have hboth := (List.mem_filter.mp hu).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
            let v1 := s2Nbr1 H hℓ_pos u
            let v2 := s2Nbr2 H hℓ_pos u
            have hq1_mem : (v1, L.getD (posIn H₁ v1) dP) ∈ φ₁ := List.mem_map.mpr ⟨v1, hboth.1, rfl⟩
            have hq2_mem : (v2, L.getD (posIn H₁ v2) dP) ∈ φ₁ := List.mem_map.mpr ⟨v2, hboth.2, rfl⟩
            have hl1 := lookupPair_mem_snd dP φV3 hV3_1 (v1, L.getD (posIn H₁ v1) dP)
              (List.mem_append_right _ hq1_mem)
            have hl2 := lookupPair_mem_snd dP φV3 hV3_1 (v2, L.getD (posIn H₁ v2) dP)
              (List.mem_append_right _ hq2_mem)
            exact ⟨hl1, hl2, (hφ1_mem _ hq1_mem).2, (hφ1_mem _ hq2_mem).2⟩
          have hdegL : ∀ u ∈ S_in, (W.filter fun y => E u y).length ≤ w - g - 1 := by
            intro u hu
            have hl := hlookup_S_in u hu
            let x1 := L.getD (posIn H₁ (s2Nbr1 H hℓ_pos u)) dP
            have hx1_prop := hIhigh_prop x1 hl.2.2.1
            have hx1_W : (W.filter fun y => R.adj x1 y).length = R.deg x1 := by
              have h1 : (W.filter fun y => R.adj x1 y).length ≤ R.deg x1 :=
                length_le_of_nodup_subset _ _ (hW_nd.filter _) (fun y hy =>
                  List.mem_filter.mpr ⟨List.mem_finRange y, (List.mem_filter.mp hy).2⟩)
              have h2 : R.deg x1 ≤ (W.filter fun y => R.adj x1 y).length :=
                length_le_of_nodup_subset _ _ ((List.nodup_finRange p).filter _) (fun y hy => by
                  have hy' := List.mem_filter.mp hy
                  have hynI : y ∉ I := fun hyI => by
                    have hbad := hI.2 x1 hx1_prop.1 y hyI
                    rw [hbad] at hy'
                    cases hy'.2
                  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hynI]⟩, hy'.2⟩)
              omega
            have hle_filt : (W.filter fun y => E u y).length ≤ (W.filter fun y => !(R.adj x1 y)).length :=
              filter_length_le_of_imp W _ _ (fun y _ hy => by
                dsimp only [E] at hy
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
                rw [hl.1] at hy
                dsimp only [x1]
                rw [hy.1]; rfl)
            have hpart := filter_add_filter_not W (fun y => R.adj x1 y)
            omega
          have hdegR : ∀ y ∈ W, (S_in.filter fun u => E u y).length ≤ w - g - 1 := fun y _ => by
            have h1 : (S_in.filter fun u => E u y).length ≤ S_in.length :=
              length_le_of_nodup_subset _ _ (hSin_nd.filter _) (fun u hu => (List.mem_filter.mp hu).1)
            omega
          have hE_sum : (S_in.map fun u => (W.filter fun y => E u y).length).sum = E_L := by
            dsimp only [E_L, S_pairs]
            rw [List.map_map]
            congr 1; apply List.map_congr_left; intro u hu
            have hl := hlookup_S_in u hu
            apply filter_length_congr
            intro y _
            dsimp only [E, Function.comp]
            rw [hl.1, hl.2.1]
          have hE_gt : (r - 1) * (w - g - 1) < (S_in.map fun u => (W.filter fun y => E u y).length).sum := by
            rw [hE_sum]; exact hEL_gt
          rcases bipartite_matching_of_edge_bound E S_in W r (w - g - 1) hSin_nd hW_nd hSin_ge_r
              hdegL hdegR hE_gt with
            ⟨Mat_raw, hMat_ge, hMat1_r, hMat2_r, hMatmem_r⟩
          let Mat := Mat_raw.take r
          have hMat_len : Mat.length = r := List.length_take_of_le hMat_ge
          have hMat_sub : ∀ q ∈ Mat, q ∈ Mat_raw := fun q hq =>
            (List.take_append_drop r Mat_raw) ▸ List.mem_append_left _ hq
          have hMat1 : (Mat.map Prod.fst).Nodup := by
            have h1 : (Mat_raw.take r).map Prod.fst = (Mat_raw.map Prod.fst).take r := List.map_take
            have hnd1 : ((Mat_raw.map Prod.fst).take r ++ (Mat_raw.map Prod.fst).drop r).Nodup := by
              rw [List.take_append_drop]; exact hMat1_r
            dsimp only [Mat]; rw [h1]
            exact (List.nodup_append.mp hnd1).1
          have hMat2 : (Mat.map Prod.snd).Nodup := by
            have h1 : (Mat_raw.take r).map Prod.snd = (Mat_raw.map Prod.snd).take r := List.map_take
            have hnd2 : ((Mat_raw.map Prod.snd).take r ++ (Mat_raw.map Prod.snd).drop r).Nodup := by
              rw [List.take_append_drop]; exact hMat2_r
            dsimp only [Mat]; rw [h1]
            exact (List.nodup_append.mp hnd2).1
          refine embed_core_from_matching H R hmc I hI hp_pos hMlt φV3 hV3_len hV3_1 hV3_2 hV3_mem
            Mat hMat_len hMat1 hMat2 (fun q hq => by
              have hm := hMatmem_r q (hMat_sub q hq)
              exact ⟨(List.mem_filter.mp hm.1).1, hW_nI q.2 hm.2.1⟩) ?_
          intro q hq q1 hq1 q2 hq2 hq1eq hq2eq
          have he := (hMatmem_r q (hMat_sub q hq)).2.2
          dsimp only [E] at he
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
          have hl1 : lookupPair dP φV3 (s2Nbr1 H hℓ_pos q.1) = q1.2 := by
            rw [← hq1eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q1 hq1
          have hl2 : lookupPair dP φV3 (s2Nbr2 H hℓ_pos q.1) = q2.2 := by
            rw [← hq2eq]; exact lookupPair_mem_snd dP φV3 hV3_1 q2 hq2
          rw [hl1, hl2] at he
          exact ⟨he.1, he.2⟩

/-! ## Section 7: Main Lower Bound Theorems for Erdős #1182 -/

theorem simple_three_good_of_119e_le {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hGc : G.IsConnected) (hGe : 119 * G.edgeCount ≤ 139 * n - 10) :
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
      let k := (10 * p) / 119
      have hk_mul : 119 * k ≤ 10 * p := Nat.mul_div_le (10 * p) 119
      have h10p_lt : 10 * p < 119 * (k + 1) := by
        have hdm := Nat.div_add_mod (10 * p) 119
        have hmod : (10 * p) % 119 < 119 := Nat.mod_lt _ (by omega)
        dsimp only [k]; omega
      have hG_le : G.edgeCount ≤ n + k := by
        have h139 : 139 * n - 10 = 119 * n + 10 * p := by dsimp only [p]; omega
        omega
      refine reduce_to_core (by omega) R htf hdegR (fun H hmc hkk' => ?_) n (by omega) (Nat.le_refl n) G hGc hG_le
      exact core_embeds_of_10p_ge_119k H R hmc htf (by omega)

theorem erdos_1182_three_good {n : Nat} (hn : 4 ≤ n) (G : PropGraph n)
    (hGc : G.IsConnected) (hGe : 119 * G.edgeCount ≤ 139 * n - 10) :
    G.IsThreeGood := by
  intro R htf
  rw [PropGraph.embedsInCompl_iff]
  exact simple_three_good_of_119e_le hn G.toSimpleGraph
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
    119 * F n ≥ 139 * n - 128 := by
  let q := (139 * n - 10) / 119
  have hq_mul : 119 * q ≤ 139 * n - 10 := by
    have := Nat.div_mul_le_self (139 * n - 10) 119
    omega
  have hq_ge : 139 * n - 10 < 119 * (q + 1) := by
    have hdm := Nat.div_add_mod (139 * n - 10) 119
    have hmod : (139 * n - 10) % 119 < 119 := Nat.mod_lt _ (by omega)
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
    exact erdos_1182_three_good hn G hGc (Nat.le_trans (Nat.mul_le_mul_left 119 hGe) hq_mul)
  have hq_le_F : q ≤ F n := le_foldl_max _ 0 q hq_mem
  omega

theorem erdos_1182_beats_seven_sixths (n : Nat) (hn : 769 ≤ n) :
    6 * F n > 7 * n := by
  have hlb := erdos_1182_lower_bound n (by omega)
  omega

end Erdos1182LowerBound



