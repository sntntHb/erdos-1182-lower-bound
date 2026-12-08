module

/-! # Erdős #1182 lower bound — Part 1 (Sections 1–5b) -/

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

theorem int_sum_map_add {α : Type} (L : List α) (f g : α → Int) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

theorem int_sum_map_sub {α : Type} (L : List α) (f g : α → Int) :
    (L.map fun x => f x - g x).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; omega

theorem int_sum_map_const {α : Type} (L : List α) (c : Int) :
    (L.map fun _ => c).sum = (L.length : Int) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp [List.map_cons, List.sum_cons, ih, Int.add_mul]
    omega

theorem int_sum_map_mul_const {α : Type} (L : List α) (c : Int) (f : α → Int) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem int_sum_nonneg {α : Type} (L : List α) (f : α → Int) (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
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


def binom7Sum (X A t : Nat) : Nat :=
  5040 * X ^ (t + 7) +
  5040 * (t + 7) * X ^ (t + 6) * A +
  2520 * (t + 7) * (t + 6) * X ^ (t + 5) * A ^ 2 +
  840 * (t + 7) * (t + 6) * (t + 5) * X ^ (t + 4) * A ^ 3 +
  210 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * X ^ (t + 3) * A ^ 4 +
  42 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * X ^ (t + 2) * A ^ 5 +
  7 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * X ^ (t + 1) * A ^ 6 +
  (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * (t + 1) * X ^ t * A ^ 7

theorem binom7_step (X A t : Nat) :
    binom7Sum X A (t + 1) +
      (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * (t + 1) * X ^ t * A ^ 8 =
      (X + A) * binom7Sum X A t := by
  dsimp only [binom7Sum]
  have hx1 : X ^ (t + 1 + 7) = X ^ t * X ^ 8 := by rw [← Nat.pow_add]
  have hx2 : X ^ (t + 1 + 6) = X ^ t * X ^ 7 := by rw [← Nat.pow_add]
  have hx3 : X ^ (t + 1 + 5) = X ^ t * X ^ 6 := by rw [← Nat.pow_add]
  have hx4 : X ^ (t + 1 + 4) = X ^ t * X ^ 5 := by rw [← Nat.pow_add]
  have hx5 : X ^ (t + 1 + 3) = X ^ t * X ^ 4 := by rw [← Nat.pow_add]
  have hx6 : X ^ (t + 1 + 2) = X ^ t * X ^ 3 := by rw [← Nat.pow_add]
  have hx7 : X ^ (t + 1 + 1) = X ^ t * X ^ 2 := by rw [← Nat.pow_add]
  have hxb : ∀ k : Nat, X ^ (t + k) = X ^ t * X ^ k := fun k => Nat.pow_add X t k
  rw [hx1, hx2, hx3, hx4, hx5, hx6, hx7]
  simp only [hxb, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  generalize X ^ t = xt
  grind

theorem binom_deg7_lb (X A : Nat) : ∀ t : Nat,
    binom7Sum X A t ≤ 5040 * (X + A) ^ (t + 7)
  | 0 => by
    dsimp only [binom7Sum]
    simp only [Nat.zero_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    grind
  | t + 1 => by
    have ih := binom_deg7_lb X A t
    have hmul := Nat.mul_le_mul_left (X + A) ih
    have hR : (X + A) * (5040 * (X + A) ^ (t + 7)) = 5040 * (X + A) ^ (t + 1 + 7) := by
      have heq : t + 1 + 7 = (t + 7) + 1 := by omega
      rw [heq, Nat.pow_succ]; grind
    have hdiff := binom7_step X A t
    omega

def deg7Poly (D c m0 m1 m2 m3 m4 m5 m6 u : Nat) : Nat :=
  D * (
    5040 * (u ^ 7 * c ^ 0) +
    5040 * m0 * (u ^ 6 * c ^ 1) +
    2520 * m0 * m1 * (u ^ 5 * c ^ 2) +
    840 * m0 * m1 * m2 * (u ^ 4 * c ^ 3) +
    210 * m0 * m1 * m2 * m3 * (u ^ 3 * c ^ 4) +
    42 * m0 * m1 * m2 * m3 * m4 * (u ^ 2 * c ^ 5) +
    7 * m0 * m1 * m2 * m3 * m4 * m5 * (u ^ 1 * c ^ 6) +
    m0 * m1 * m2 * m3 * m4 * m5 * m6 * (u ^ 0 * c ^ 7))

theorem d7_deg7Poly (d D c m0 m1 m2 m3 m4 m5 m6 u : Nat) :
    d ^ 7 * deg7Poly D c m0 m1 m2 m3 m4 m5 m6 u =
      deg7Poly D c (d * m0) (d * m1) (d * m2) (d * m3) (d * m4) (d * m5) (d * m6) (d * u) := by
  dsimp only [deg7Poly]
  generalize d = dd
  simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.one_mul]
  rw [Nat.mul_left_comm (dd ^ 7) D]
  congr 1
  simp only [Nat.mul_add, Nat.mul_pow]
  have h0 : dd ^ 7 * (5040 * u ^ 7) = 5040 * (dd ^ 7 * u ^ 7) := by grind
  have h1 : dd ^ 7 * (5040 * m0 * (u ^ 6 * c)) = 5040 * (dd * m0) * (dd ^ 6 * u ^ 6 * c) := by grind
  have h2 : dd ^ 7 * (2520 * m0 * m1 * (u ^ 5 * c ^ 2)) = 2520 * (dd * m0) * (dd * m1) * (dd ^ 5 * u ^ 5 * c ^ 2) := by grind
  have h3 : dd ^ 7 * (840 * m0 * m1 * m2 * (u ^ 4 * c ^ 3)) = 840 * (dd * m0) * (dd * m1) * (dd * m2) * (dd ^ 4 * u ^ 4 * c ^ 3) := by grind
  have h4 : dd ^ 7 * (210 * m0 * m1 * m2 * m3 * (u ^ 3 * c ^ 4)) =
      210 * (dd * m0) * (dd * m1) * (dd * m2) * (dd * m3) * (dd ^ 3 * u ^ 3 * c ^ 4) := by grind
  have h5 : dd ^ 7 * (42 * m0 * m1 * m2 * m3 * m4 * (u ^ 2 * c ^ 5)) =
      42 * (dd * m0) * (dd * m1) * (dd * m2) * (dd * m3) * (dd * m4) * (dd ^ 2 * u ^ 2 * c ^ 5) := by grind
  have h6 : dd ^ 7 * (7 * m0 * m1 * m2 * m3 * m4 * m5 * (u * c ^ 6)) =
      7 * (dd * m0) * (dd * m1) * (dd * m2) * (dd * m3) * (dd * m4) * (dd * m5) * (dd * u * c ^ 6) := by grind
  have h7 : dd ^ 7 * (m0 * m1 * m2 * m3 * m4 * m5 * m6 * c ^ 7) =
      dd * m0 * (dd * m1) * (dd * m2) * (dd * m3) * (dd * m4) * (dd * m5) * (dd * m6) * c ^ 7 := by grind
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem term_le_mul7 (k D u c X Xr A i : Nat)
    (h : u ^ (7 - i) * c ^ i * X ^ 7 ≤ u ^ 7 * (Xr * A ^ i)) :
    D * (k * (u ^ (7 - i) * c ^ i)) * X ^ 7 ≤ D * u ^ 7 * (k * Xr * A ^ i) := by
  have h1 := Nat.mul_le_mul_left (D * k) h
  have hL : D * k * (u ^ (7 - i) * c ^ i * X ^ 7) = D * (k * (u ^ (7 - i) * c ^ i)) * X ^ 7 := by
    rw [← Nat.mul_assoc, Nat.mul_assoc D]
  have hR : D * k * (u ^ 7 * (Xr * A ^ i)) = D * u ^ 7 * (k * Xr * A ^ i) := by
    calc D * k * (u ^ 7 * (Xr * A ^ i)) = D * (k * (u ^ 7 * (Xr * A ^ i))) := Nat.mul_assoc _ _ _
      _ = D * (u ^ 7 * (k * (Xr * A ^ i))) := by rw [Nat.mul_left_comm k (u ^ 7)]
      _ = D * u ^ 7 * (k * Xr * A ^ i) := by rw [← Nat.mul_assoc D (u ^ 7), ← Nat.mul_assoc k Xr]
  rw [← hL, ← hR]; exact h1

theorem amp_deg7_core (X A m scale c N D : Nat) (hm7 : 7 ≤ m)
    (hc_le : c * (X + A) ≤ scale * m * A) (hc_pos : c < scale * m)
    (hpoly : N * 5040 * (scale * m - c) ^ 7 ≤ deg7Poly D c m (m - 1) (m - 2) (m - 3) (m - 4) (m - 5) (m - 6) (scale * m - c)) :
    N * X ^ m ≤ D * (X + A) ^ m := by
  let t := m - 7
  let u := scale * m - c
  have hmt : m = t + 7 := by dsimp only [t]; omega
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hu_add : u + c = scale * m := by dsimp only [u]; omega
  have hux : c * X ≤ u * A := by
    have h1 : c * X + c * A ≤ u * A + c * A := by
      calc c * X + c * A = c * (X + A) := (Nat.mul_add c X A).symm
        _ ≤ scale * m * A := hc_le
        _ = (u + c) * A := by rw [hu_add]
        _ = u * A + c * A := Nat.add_mul u c A
    omega
  have hm1 : m - 1 = t + 6 := by omega
  have hm2 : m - 2 = t + 5 := by omega
  have hm3 : m - 3 = t + 4 := by omega
  have hm4 : m - 4 = t + 3 := by omega
  have hm5 : m - 5 = t + 2 := by omega
  have hm6 : m - 6 = t + 1 := by omega
  change N * 5040 * u ^ 7 ≤ deg7Poly D c m (m - 1) (m - 2) (m - 3) (m - 4) (m - 5) (m - 6) u at hpoly
  rw [hm1, hm2, hm3, hm4, hm5, hm6] at hpoly
  rw [hmt] at hpoly ⊢
  have hpow_step : ∀ i : Nat, i ≤ 7 →
      u ^ (7 - i) * c ^ i * X ^ (t + 7) ≤ u ^ 7 * (X ^ (t + 7 - i) * A ^ i) := by
    intro i hi
    have h1 : (c * X) ^ i ≤ (u * A) ^ i := Nat.pow_le_pow_left hux i
    rw [Nat.mul_pow, Nat.mul_pow] at h1
    have h2 := Nat.mul_le_mul_left (u ^ (7 - i)) h1
    have hu_eq : u ^ (7 - i) * (u ^ i * A ^ i) = u ^ 7 * A ^ i := by
      calc u ^ (7 - i) * (u ^ i * A ^ i) = (u ^ (7 - i) * u ^ i) * A ^ i := (Nat.mul_assoc _ _ _).symm
        _ = u ^ (7 - i + i) * A ^ i := by rw [← Nat.pow_add]
        _ = u ^ 7 * A ^ i := by rw [Nat.sub_add_cancel hi]
    have hX_split : X ^ (t + 7) = X ^ (t + 7 - i) * X ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_trans hi (Nat.le_add_left 7 t))]
    have h3 := Nat.mul_le_mul_left (X ^ (t + 7 - i)) h2
    rw [hu_eq] at h3
    calc u ^ (7 - i) * c ^ i * X ^ (t + 7)
        = X ^ (t + 7 - i) * (u ^ (7 - i) * (c ^ i * X ^ i)) := by
          rw [hX_split, Nat.mul_assoc (u ^ (7 - i)), Nat.mul_left_comm (c ^ i) (X ^ (t + 7 - i)),
              Nat.mul_left_comm (u ^ (7 - i)) (X ^ (t + 7 - i))]
      _ ≤ X ^ (t + 7 - i) * (u ^ 7 * A ^ i) := h3
      _ = u ^ 7 * (X ^ (t + 7 - i) * A ^ i) := by rw [Nat.mul_left_comm]
  have hXt : ∀ i : Nat, i ≤ 7 → X ^ (t + 7 - i) = X ^ t * X ^ (7 - i) := fun i hi => by
    have : t + 7 - i = t + (7 - i) := by omega
    rw [this, Nat.pow_add]
  have hp_i : ∀ i : Nat, i ≤ 7 → u ^ (7 - i) * c ^ i * X ^ 7 ≤ u ^ 7 * (X ^ (7 - i) * A ^ i) := by
    intro i hi
    have hs := hpow_step i hi
    rw [Nat.pow_add X t 7, hXt i hi] at hs
    by_cases hX0 : X = 0
    · subst hX0; simp [Nat.zero_pow (by omega : 0 < 7)]
    · have hXt_pos : 0 < X ^ t := Nat.pow_pos (by omega)
      have hs' : X ^ t * (u ^ (7 - i) * c ^ i * X ^ 7) ≤ X ^ t * (u ^ 7 * (X ^ (7 - i) * A ^ i)) := by
        calc X ^ t * (u ^ (7 - i) * c ^ i * X ^ 7)
            = u ^ (7 - i) * c ^ i * (X ^ t * X ^ 7) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (X ^ t), Nat.mul_assoc]
          _ ≤ u ^ 7 * (X ^ t * X ^ (7 - i) * A ^ i) := hs
          _ = X ^ t * (u ^ 7 * (X ^ (7 - i) * A ^ i)) := by
              rw [Nat.mul_assoc (X ^ t), Nat.mul_left_comm (u ^ 7)]
      exact Nat.le_of_mul_le_mul_left hs' hXt_pos
  generalize ht7 : t + 7 = m0 at hpoly ⊢
  generalize ht6 : t + 6 = m1 at hpoly ⊢
  generalize ht5 : t + 5 = m2 at hpoly ⊢
  generalize ht4 : t + 4 = m3 at hpoly ⊢
  generalize ht3 : t + 3 = m4 at hpoly ⊢
  generalize ht2 : t + 2 = m5 at hpoly ⊢
  generalize ht1 : t + 1 = m6 at hpoly ⊢
  have hS0 := term_le_mul7 5040 D u c X (X ^ 7) A 0 (hp_i 0 (by decide))
  have hS1 := term_le_mul7 (5040 * m0) D u c X (X ^ 6) A 1 (hp_i 1 (by decide))
  have hS2 := term_le_mul7 (2520 * m0 * m1) D u c X (X ^ 5) A 2 (hp_i 2 (by decide))
  have hS3 := term_le_mul7 (840 * m0 * m1 * m2) D u c X (X ^ 4) A 3 (hp_i 3 (by decide))
  have hS4 := term_le_mul7 (210 * m0 * m1 * m2 * m3) D u c X (X ^ 3) A 4 (hp_i 4 (by decide))
  have hS5 := term_le_mul7 (42 * m0 * m1 * m2 * m3 * m4) D u c X (X ^ 2) A 5 (hp_i 5 (by decide))
  have hS6 := term_le_mul7 (7 * m0 * m1 * m2 * m3 * m4 * m5) D u c X (X ^ 1) A 6 (hp_i 6 (by decide))
  have hS7 := term_le_mul7 (m0 * m1 * m2 * m3 * m4 * m5 * m6) D u c X (X ^ 0) A 7 (hp_i 7 (by decide))
  have hadd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS0 hS1) (Nat.add_le_add hS2 hS3))
    (Nat.add_le_add (Nat.add_le_add hS4 hS5) (Nat.add_le_add hS6 hS7))
  have hpoly_u : N * 5040 * u ^ 7 ≤ deg7Poly D c m0 m1 m2 m3 m4 m5 m6 u := hpoly
  have hpoly_X7 := Nat.mul_le_mul_right (X ^ 7) hpoly_u
  have hL_deg : deg7Poly D c m0 m1 m2 m3 m4 m5 m6 u * X ^ 7 =
      D * (5040 * (u ^ 7 * c ^ 0)) * X ^ 7 +
      D * (5040 * m0 * (u ^ 6 * c ^ 1)) * X ^ 7 +
      (D * (2520 * m0 * m1 * (u ^ 5 * c ^ 2)) * X ^ 7 +
       D * (840 * m0 * m1 * m2 * (u ^ 4 * c ^ 3)) * X ^ 7) +
      (D * (210 * m0 * m1 * m2 * m3 * (u ^ 3 * c ^ 4)) * X ^ 7 +
       D * (42 * m0 * m1 * m2 * m3 * m4 * (u ^ 2 * c ^ 5)) * X ^ 7 +
       (D * (7 * m0 * m1 * m2 * m3 * m4 * m5 * (u ^ 1 * c ^ 6)) * X ^ 7 +
        D * (m0 * m1 * m2 * m3 * m4 * m5 * m6 * (u ^ 0 * c ^ 7)) * X ^ 7)) := by
    dsimp only [deg7Poly]
    simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
  have hR_deg : D * u ^ 7 * (5040 * X ^ 7 * A ^ 0) + D * u ^ 7 * (5040 * m0 * X ^ 6 * A ^ 1) +
      (D * u ^ 7 * (2520 * m0 * m1 * X ^ 5 * A ^ 2) +
       D * u ^ 7 * (840 * m0 * m1 * m2 * X ^ 4 * A ^ 3)) +
      (D * u ^ 7 * (210 * m0 * m1 * m2 * m3 * X ^ 3 * A ^ 4) +
       D * u ^ 7 * (42 * m0 * m1 * m2 * m3 * m4 * X ^ 2 * A ^ 5) +
       (D * u ^ 7 * (7 * m0 * m1 * m2 * m3 * m4 * m5 * X ^ 1 * A ^ 6) +
        D * u ^ 7 * (m0 * m1 * m2 * m3 * m4 * m5 * m6 * X ^ 0 * A ^ 7))) =
      D * u ^ 7 * (5040 * X ^ 7 + 5040 * m0 * X ^ 6 * A + 2520 * m0 * m1 * X ^ 5 * A ^ 2 +
        840 * m0 * m1 * m2 * X ^ 4 * A ^ 3 + 210 * m0 * m1 * m2 * m3 * X ^ 3 * A ^ 4 +
        42 * m0 * m1 * m2 * m3 * m4 * X ^ 2 * A ^ 5 + 7 * m0 * m1 * m2 * m3 * m4 * m5 * X * A ^ 6 +
        m0 * m1 * m2 * m3 * m4 * m5 * m6 * A ^ 7) := by
    simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.mul_add, Nat.add_assoc]
  have hadd_rw : deg7Poly D c m0 m1 m2 m3 m4 m5 m6 u * X ^ 7 ≤ D * u ^ 7 * (
      5040 * X ^ 7 + 5040 * m0 * X ^ 6 * A + 2520 * m0 * m1 * X ^ 5 * A ^ 2 +
      840 * m0 * m1 * m2 * X ^ 4 * A ^ 3 + 210 * m0 * m1 * m2 * m3 * X ^ 3 * A ^ 4 +
      42 * m0 * m1 * m2 * m3 * m4 * X ^ 2 * A ^ 5 + 7 * m0 * m1 * m2 * m3 * m4 * m5 * X * A ^ 6 +
      m0 * m1 * m2 * m3 * m4 * m5 * m6 * A ^ 7) := by
    rw [hL_deg, ← hR_deg]; exact hadd
  have hmain := Nat.le_trans hpoly_X7 hadd_rw
  have hmulXt := Nat.mul_le_mul_left (X ^ t) hmain
  have hR_bin : X ^ t * (D * u ^ 7 * (
      5040 * X ^ 7 + 5040 * m0 * X ^ 6 * A + 2520 * m0 * m1 * X ^ 5 * A ^ 2 +
      840 * m0 * m1 * m2 * X ^ 4 * A ^ 3 + 210 * m0 * m1 * m2 * m3 * X ^ 3 * A ^ 4 +
      42 * m0 * m1 * m2 * m3 * m4 * X ^ 2 * A ^ 5 + 7 * m0 * m1 * m2 * m3 * m4 * m5 * X * A ^ 6 +
      m0 * m1 * m2 * m3 * m4 * m5 * m6 * A ^ 7)) =
      D * u ^ 7 * binom7Sum X A t := by
    dsimp only [binom7Sum]
    rw [← ht7, ← ht6, ← ht5, ← ht4, ← ht3, ← ht2, ← ht1]
    rw [Nat.mul_left_comm (X ^ t) (D * u ^ 7)]
    congr 1
    have hpow : ∀ k : Nat, X ^ t * X ^ k = X ^ (t + k) := fun k => (Nat.pow_add X t k).symm
    have ha : ∀ a b : Nat, X ^ t * (a * X ^ b) = a * X ^ (t + b) := fun a b => by rw [Nat.mul_left_comm, hpow]
    have hb : ∀ a b k : Nat, X ^ t * (a * X ^ b * k) = a * X ^ (t + b) * k := fun a b k => by
      rw [← Nat.mul_assoc (X ^ t), ha, Nat.mul_assoc]
    have h0' : X ^ t * (5040 * X ^ 7) = 5040 * X ^ (t + 7) := ha _ _
    have h1' : X ^ t * (5040 * (t + 7) * X ^ 6 * A) = 5040 * (t + 7) * X ^ (t + 6) * A := hb _ _ _
    have h2' : X ^ t * (2520 * (t + 7) * (t + 6) * X ^ 5 * A ^ 2) = 2520 * (t + 7) * (t + 6) * X ^ (t + 5) * A ^ 2 := hb _ _ _
    have h3' : X ^ t * (840 * (t + 7) * (t + 6) * (t + 5) * X ^ 4 * A ^ 3) = 840 * (t + 7) * (t + 6) * (t + 5) * X ^ (t + 4) * A ^ 3 := hb _ _ _
    have h4' : X ^ t * (210 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * X ^ 3 * A ^ 4) = 210 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * X ^ (t + 3) * A ^ 4 := hb _ _ _
    have h5' : X ^ t * (42 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * X ^ 2 * A ^ 5) = 42 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * X ^ (t + 2) * A ^ 5 := hb _ _ _
    have h6' : X ^ t * (7 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * X * A ^ 6) =
        7 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * X ^ (t + 1) * A ^ 6 := by
      have h1 : X ^ t * (7 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * X * A ^ 6) =
          X ^ t * (7 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * X ^ 1 * A ^ 6) := by
        rw [Nat.pow_one]
      rw [h1]
      exact hb (7 * (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2)) 1 (A ^ 6)
    have h7' : X ^ t * ((t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * (t + 1) * A ^ 7) =
        (t + 7) * (t + 6) * (t + 5) * (t + 4) * (t + 3) * (t + 2) * (t + 1) * X ^ t * A ^ 7 := by
      rw [← Nat.mul_assoc, Nat.mul_comm (X ^ t), Nat.mul_assoc]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      h0', h1', h2', h3', h4', h5', h6', h7']
  rw [hR_bin] at hmulXt
  have hbin := Nat.mul_le_mul_left (D * u ^ 7) (binom_deg7_lb X A t)
  rw [ht7] at hbin
  have hfin := Nat.le_trans hmulXt hbin
  have hL_eq : X ^ t * (N * 5040 * u ^ 7 * X ^ 7) = (5040 * u ^ 7) * (N * X ^ m0) := by
    rw [← ht7, Nat.pow_add X t 7]; grind
  have hR_eq : D * u ^ 7 * (5040 * (X + A) ^ m0) = (5040 * u ^ 7) * (D * (X + A) ^ m0) := by grind
  rw [hL_eq, hR_eq] at hfin
  exact Nat.le_of_mul_le_mul_left hfin (Nat.mul_pos (by decide) (Nat.pow_pos hu_pos))

-- Reflected VP2
def vAdd {α : Type} (add : α → α → α) : List α → List α → List α
  | [], bs => bs | as, [] => as | a :: as, b :: bs => add a b :: vAdd add as bs
def vScale {α : Type} (mul : α → α → α) (a : α) : List α → List α
  | [] => [] | b :: bs => mul a b :: vScale mul a bs
def vMul {α : Type} (zero : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => [] | a :: as, bs => vAdd add (vScale mul a bs) (zero :: vMul zero add mul as bs)
def vLe {α : Type} (zero : α) (le : α → α → Bool) : List α → List α → Bool
  | [], _ => true | a :: as, [] => le a zero && vLe zero le as [] | a :: as, b :: bs => le a b && vLe zero le as bs
def vEval {α : Type} (ev : α → Nat) (x : Nat) : List α → Nat
  | [] => 0 | a :: as => ev a + x * vEval ev x as

theorem vEval_vAdd {α : Type} (ev : α → Nat) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (x : Nat) :
    ∀ p q : List α, vEval ev x (vAdd add p q) = vEval ev x p + vEval ev x q
  | [], _ => by simp [vAdd, vEval] | _ :: _, [] => by simp [vAdd, vEval]
  | a :: as, b :: bs => by simp only [vAdd, vEval]; rw [hadd a b, vEval_vAdd ev add hadd x as bs, Nat.mul_add]; omega

theorem vEval_vScale {α : Type} (ev : α → Nat) (mul : α → α → α)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : Nat) (a : α) :
    ∀ bs : List α, vEval ev x (vScale mul a bs) = ev a * vEval ev x bs
  | [] => by simp [vScale, vEval]
  | b :: bs => by
    simp only [vScale, vEval]
    rw [hmul a b, vEval_vScale ev mul hmul x a bs, Nat.mul_add]
    have h1 : x * (ev a * vEval ev x bs) = ev a * (x * vEval ev x bs) := by rw [Nat.mul_left_comm]
    omega

theorem vEval_vMul {α : Type} (ev : α → Nat) (zero : α) (add mul : α → α → α)
    (hz : ev zero = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : Nat) :
    ∀ p q : List α, vEval ev x (vMul zero add mul p q) = vEval ev x p * vEval ev x q
  | [], _ => by simp [vMul, vEval]
  | a :: as, bs => by
    simp only [vMul]; rw [vEval_vAdd ev add hadd x, vEval_vScale ev mul hmul x]
    simp only [vEval, hz, Nat.zero_add]; rw [vEval_vMul ev zero add mul hz hadd hmul x as bs, Nat.add_mul, Nat.mul_assoc]

theorem vLe_sound {α : Type} (ev : α → Nat) (zero : α) (le : α → α → Bool)
    (hz : ev zero = 0) (hle : ∀ a b, le a b = true → ev a ≤ ev b) (x : Nat) :
    ∀ p q : List α, vLe zero le p q = true → vEval ev x p ≤ vEval ev x q
  | [], _, _ => by simp [vEval]
  | a :: as, [], h => by
    simp only [vLe, Bool.and_eq_true] at h
    have h1 := hle a zero h.1; have h2 := vLe_sound ev zero le hz hle x as [] h.2
    rw [hz] at h1; simp only [vEval] at h2 ⊢
    have h3 : vEval ev x as = 0 := Nat.le_zero.mp h2; rw [h3, Nat.mul_zero]; omega
  | a :: as, b :: bs, h => by
    simp only [vLe, Bool.and_eq_true] at h
    have h1 := hle a b h.1; have h2 := vLe_sound ev zero le hz hle x as bs h.2
    simp only [vEval]; have h3 : x * vEval ev x as ≤ x * vEval ev x bs := Nat.mul_le_mul_left x h2; omega

abbrev VP1 := List Nat
abbrev VP2 := List VP1
def vadd1 := vAdd Nat.add
def vmul1 := vMul 0 Nat.add Nat.mul
def vle1 := vLe 0 Nat.ble
def vev1 (x0 : Nat) := vEval id x0
def vadd2 := vAdd vadd1
def vmul2 := vMul ([] : VP1) vadd1 vmul1
def vle2 := vLe ([] : VP1) vle1
def vev2 (x0 x1 : Nat) := vEval (vev1 x0) x1
theorem vev1_add (x0 : Nat) (a b : VP1) : vev1 x0 (vadd1 a b) = vev1 x0 a + vev1 x0 b :=
  vEval_vAdd id Nat.add (fun _ _ => rfl) x0 a b
theorem vev1_mul (x0 : Nat) (a b : VP1) : vev1 x0 (vmul1 a b) = vev1 x0 a * vev1 x0 b :=
  vEval_vMul id 0 Nat.add Nat.mul rfl (fun _ _ => rfl) (fun _ _ => rfl) x0 a b
theorem vle1_ok (x0 : Nat) (a b : VP1) : vle1 a b = true → vev1 x0 a ≤ vev1 x0 b :=
  vLe_sound id 0 Nat.ble rfl (fun _ _ h => Nat.ble_eq.mp h) x0 a b
theorem vev2_add (x0 x1 : Nat) (a b : VP2) : vev2 x0 x1 (vadd2 a b) = vev2 x0 x1 a + vev2 x0 x1 b :=
  vEval_vAdd (vev1 x0) vadd1 (vev1_add x0) x1 a b
theorem vev2_mul (x0 x1 : Nat) (a b : VP2) : vev2 x0 x1 (vmul2 a b) = vev2 x0 x1 a * vev2 x0 x1 b :=
  vEval_vMul (vev1 x0) [] vadd1 vmul1 rfl (vev1_add x0) (vev1_mul x0) x1 a b
theorem vle2_ok (x0 x1 : Nat) (a b : VP2) : vle2 a b = true → vev2 x0 x1 a ≤ vev2 x0 x1 b :=
  vLe_sound (vev1 x0) [] vle1 rfl (vle1_ok x0) x1 a b

def p2Const (k : Nat) : VP2 := [[k]]
def p2Lin (a b : Nat) : VP2 := [[0, a], [b]]
def p2Pow (p : VP2) : Nat → VP2 | 0 => [[1]] | n + 1 => vmul2 p (p2Pow p n)
theorem vev2_const (x0 x1 k : Nat) : vev2 x0 x1 (p2Const k) = k := by simp [p2Const, vev2, vev1, vEval]
theorem vev2_lin (x0 x1 a b : Nat) : vev2 x0 x1 (p2Lin a b) = a * x0 + b * x1 := by
  simp only [p2Lin, vev2, vev1, vEval, Nat.mul_zero, Nat.add_zero]
  calc 0 + x0 * a + x1 * b = a * x0 + b * x1 := by rw [Nat.zero_add, Nat.mul_comm x0 a, Nat.mul_comm x1 b]
theorem vev2_pow (x0 x1 : Nat) (p : VP2) : ∀ n, vev2 x0 x1 (p2Pow p n) = (vev2 x0 x1 p) ^ n
  | 0 => by simp [p2Pow, vev2, vev1, vEval]
  | n + 1 => by rw [p2Pow, vev2_mul, vev2_pow x0 x1 p n, Nat.pow_succ]; exact Nat.mul_comm _ _

def p2deg7_rhs (c D : Nat) (m0 m1 m2 m3 m4 m5 m6 u : VP2) : VP2 :=
  vmul2 (p2Const D) (
    vadd2 (vmul2 (p2Const 5040) (vmul2 (p2Pow u 7) (p2Const (c ^ 0)))) (
    vadd2 (vmul2 (vmul2 (p2Const 5040) m0) (vmul2 (p2Pow u 6) (p2Const (c ^ 1)))) (
    vadd2 (vmul2 (vmul2 (vmul2 (p2Const 2520) m0) m1) (vmul2 (p2Pow u 5) (p2Const (c ^ 2)))) (
    vadd2 (vmul2 (vmul2 (vmul2 (vmul2 (p2Const 840) m0) m1) m2) (vmul2 (p2Pow u 4) (p2Const (c ^ 3)))) (
    vadd2 (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 (p2Const 210) m0) m1) m2) m3) (vmul2 (p2Pow u 3) (p2Const (c ^ 4)))) (
    vadd2 (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 (p2Const 42) m0) m1) m2) m3) m4) (vmul2 (p2Pow u 2) (p2Const (c ^ 5)))) (
    vadd2 (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 (p2Const 7) m0) m1) m2) m3) m4) m5) (vmul2 (p2Pow u 1) (p2Const (c ^ 6))))
         (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 (vmul2 m0 m1) m2) m3) m4) m5) (vmul2 m6 (vmul2 (p2Pow u 0) (p2Const (c ^ 7))))))))))))

theorem eval_p2deg7_rhs (x0 x1 c D : Nat) (m0 m1 m2 m3 m4 m5 m6 u : VP2) :
    vev2 x0 x1 (p2deg7_rhs c D m0 m1 m2 m3 m4 m5 m6 u) =
    deg7Poly D c (vev2 x0 x1 m0) (vev2 x0 x1 m1) (vev2 x0 x1 m2) (vev2 x0 x1 m3) (vev2 x0 x1 m4) (vev2 x0 x1 m5) (vev2 x0 x1 m6) (vev2 x0 x1 u) := by
  dsimp only [p2deg7_rhs, deg7Poly]
  simp only [vev2_mul, vev2_add, vev2_const, vev2_pow, ← Nat.mul_assoc, ← Nat.add_assoc]

-- Clean wrapper: takes pre-evaluated Nat bound from top-level chk!
theorem amp_deg7_bernstein_eval (X A m N D m_lo m_hi : Nat)
    (hm_lo : m_lo ≤ m) (hm_hi : m ≤ m_hi) (h7 : 7 ≤ m_lo) (hlt : m_lo < m_hi)
    (h1699 : 1699 * (X + A) ≤ 1000 * m * A)
    (hchk_nat :
      let x := m - m_lo
      let y := m_hi - m
      let ev := fun a b => a * x + b * y
      let u := ev (1000 * m_hi - 1699) (1000 * m_lo - 1699)
      N * 5040 * u ^ 7 ≤ deg7Poly D 1699 (ev m_hi m_lo) (ev (m_hi - 1) (m_lo - 1))
        (ev (m_hi - 2) (m_lo - 2)) (ev (m_hi - 3) (m_lo - 3)) (ev (m_hi - 4) (m_lo - 4))
        (ev (m_hi - 5) (m_lo - 5)) (ev (m_hi - 6) (m_lo - 6)) u) :
    N * X ^ m ≤ D * (X + A) ^ m := by
  refine amp_deg7_core X A m 1000 1699 N D (by omega) h1699 (by omega) ?_
  let d := m_hi - m_lo
  let x := m - m_lo
  let y := m_hi - m
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hxy : x + y = d := by dsimp only [x, y, d]; omega
  have hm_d : m_hi * x + m_lo * y = d * m := by
    have h1 : d + m_lo = m_hi := by dsimp only [d]; omega
    calc m_hi * x + m_lo * y = (d + m_lo) * x + m_lo * y := by rw [h1]
      _ = d * x + (m_lo * x + m_lo * y) := by rw [Nat.add_mul, Nat.add_assoc]
      _ = d * x + m_lo * d := by rw [← Nat.mul_add, hxy]
      _ = d * (x + m_lo) := by rw [Nat.mul_comm m_lo d, ← Nat.mul_add]
      _ = d * m := by congr 1; dsimp only [x]; omega
  have hm_k : ∀ j : Nat, j ≤ 6 → (m_hi - j) * x + (m_lo - j) * y = d * (m - j) := fun j hj => by
    have ha : j ≤ m_hi := by omega
    have hb : j ≤ m_lo := by omega
    have hadd : (m_hi - j) * x + (m_lo - j) * y + d * j = d * (m - j) + d * j := by
      have hdj : j * x + j * y = d * j := by rw [← Nat.mul_add, hxy, Nat.mul_comm]
      have hL : (m_hi - j) * x + (m_lo - j) * y + d * j =
          ((m_hi - j) * x + j * x) + ((m_lo - j) * y + j * y) := by omega
      rw [hL, ← Nat.add_mul, Nat.sub_add_cancel ha, ← Nat.add_mul, Nat.sub_add_cancel hb]
      have hR : d * (m - j) + d * j = d * m := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      rw [hm_d, hR]
    exact Nat.add_right_cancel hadd
  have hup : (1000 * m_hi - 1699) * x + (1000 * m_lo - 1699) * y = d * (1000 * m - 1699) := by
    have ha : 1699 ≤ 1000 * m_hi := by omega
    have hb : 1699 ≤ 1000 * m_lo := by omega
    have hadd : (1000 * m_hi - 1699) * x + (1000 * m_lo - 1699) * y + d * 1699 = d * (1000 * m - 1699) + d * 1699 := by
      have hd1699 : 1699 * x + 1699 * y = d * 1699 := by rw [← Nat.mul_add, hxy, Nat.mul_comm]
      have hL : (1000 * m_hi - 1699) * x + (1000 * m_lo - 1699) * y + d * 1699 =
          ((1000 * m_hi - 1699) * x + 1699 * x) + ((1000 * m_lo - 1699) * y + 1699 * y) := by omega
      rw [hL, ← Nat.add_mul, Nat.sub_add_cancel ha, ← Nat.add_mul, Nat.sub_add_cancel hb]
      have hR : d * (1000 * m - 1699) + d * 1699 = d * (1000 * m) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      rw [hR]
      calc 1000 * m_hi * x + 1000 * m_lo * y = 1000 * (m_hi * x + m_lo * y) := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
        _ = d * (1000 * m) := by rw [hm_d, Nat.mul_left_comm]
    exact Nat.add_right_cancel hadd
  dsimp only at hchk_nat
  rw [hup, hm_d, hm_k 1 (by decide), hm_k 2 (by decide), hm_k 3 (by decide),
      hm_k 4 (by decide), hm_k 5 (by decide), hm_k 6 (by decide)] at hchk_nat
  have hL : d ^ 7 * (N * 5040 * (1000 * m - 1699) ^ 7) = N * 5040 * (d * (1000 * m - 1699)) ^ 7 := by
    rw [Nat.mul_pow, Nat.mul_left_comm (N * 5040)]
  have hmul : d ^ 7 * (N * 5040 * (1000 * m - 1699) ^ 7) ≤
      d ^ 7 * deg7Poly D 1699 m (m - 1) (m - 2) (m - 3) (m - 4) (m - 5) (m - 6) (1000 * m - 1699) := by
    rw [hL, d7_deg7Poly]
    exact hchk_nat
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hd_pos)

-- Top-level VP2 checks
def lhs_1780 : VP2 := vmul2 (p2Const (592 * 5040)) (p2Pow (p2Lin 50 861) 7)
def rhs_1780 : VP2 := p2deg7_rhs 89 100 (p2Lin 1 19) (p2Lin 1 18) (p2Lin 1 17) (p2Lin 1 16) (p2Lin 1 15) (p2Lin 1 14) (p2Lin 1 13) (p2Lin 50 861)
theorem chk_1780 : vle2 lhs_1780 rhs_1780 = true := rfl

def lhs_120 : VP2 := vmul2 (p2Const (5466 * 5040)) (p2Pow (p2Lin 1000 118301) 7)
def rhs_120 : VP2 := p2deg7_rhs 1699 1000 (p2Lin 1 120) (p2Lin 1 119) (p2Lin 1 118) (p2Lin 1 117) (p2Lin 1 116) (p2Lin 1 115) (p2Lin 1 114) (p2Lin 1000 118301)
theorem chk_120 : vle2 lhs_120 rhs_120 = true := rfl

def lhs_b19 : VP2 := vmul2 (p2Const (565 * 5040)) (p2Pow (p2Lin 27301 17301) 7)
def rhs_b19 : VP2 := p2deg7_rhs 1699 100 (p2Lin 29 19) (p2Lin 28 18) (p2Lin 27 17) (p2Lin 26 16) (p2Lin 25 15) (p2Lin 24 14) (p2Lin 23 13) (p2Lin 27301 17301)
theorem chk_b19 : vle2 lhs_b19 rhs_b19 = true := rfl

def lhs_b30 : VP2 := vmul2 (p2Const (557 * 5040)) (p2Pow (p2Lin 47301 28301) 7)
def rhs_b30 : VP2 := p2deg7_rhs 1699 100 (p2Lin 49 30) (p2Lin 48 29) (p2Lin 47 28) (p2Lin 46 27) (p2Lin 45 26) (p2Lin 44 25) (p2Lin 43 24) (p2Lin 47301 28301)
theorem chk_b30 : vle2 lhs_b30 rhs_b30 = true := rfl

def lhs_b50 : VP2 := vmul2 (p2Const (552 * 5040)) (p2Pow (p2Lin 77301 48301) 7)
def rhs_b50 : VP2 := p2deg7_rhs 1699 100 (p2Lin 79 50) (p2Lin 78 49) (p2Lin 77 48) (p2Lin 76 47) (p2Lin 75 46) (p2Lin 74 45) (p2Lin 73 44) (p2Lin 77301 48301)
theorem chk_b50 : vle2 lhs_b50 rhs_b50 = true := rfl

def lhs_b80 : VP2 := vmul2 (p2Const (5505 * 5040)) (p2Pow (p2Lin 117301 78301) 7)
def rhs_b80 : VP2 := p2deg7_rhs 1699 1000 (p2Lin 119 80) (p2Lin 118 79) (p2Lin 117 78) (p2Lin 116 77) (p2Lin 115 76) (p2Lin 114 75) (p2Lin 113 74) (p2Lin 117301 78301)
theorem chk_b80 : vle2 lhs_b80 rhs_b80 = true := rfl

theorem amp_deg7_1780 (X A m : Nat) (hm : 19 ≤ m) (h1780 : 1780 * (X + A) ≤ 1000 * m * A) :
    592 * X ^ m ≤ 100 * (X + A) ^ m := by
  have h89 : 89 * (X + A) ≤ 50 * m * A := by
    have h1 : 20 * (89 * (X + A)) ≤ 20 * (50 * m * A) := by
      calc 20 * (89 * (X + A)) = 1780 * (X + A) := by grind
        _ ≤ 1000 * m * A := h1780
        _ = 20 * (50 * m * A) := by grind
    exact Nat.le_of_mul_le_mul_left h1 (by decide)
  refine amp_deg7_core X A m 50 89 592 100 (by omega) h89 (by omega) ?_
  let s := m - 19
  have hs := vle2_ok s 1 lhs_1780 rhs_1780 chk_1780
  rw [lhs_1780, rhs_1780, eval_p2deg7_rhs] at hs
  simp only [vev2_mul, vev2_const, vev2_pow, vev2_lin, Nat.mul_one, Nat.one_mul] at hs
  have hu : 50 * m - 89 = 50 * s + 861 := by omega
  have hm1 : m - 1 = s + 18 := by omega
  have hm2 : m - 2 = s + 17 := by omega
  have hm3 : m - 3 = s + 16 := by omega
  have hm4 : m - 4 = s + 15 := by omega
  have hm5 : m - 5 = s + 14 := by omega
  have hm6 : m - 6 = s + 13 := by omega
  have hm0 : m = s + 19 := by omega
  rw [hu, hm1, hm2, hm3, hm4, hm5, hm6, hm0]
  exact hs

theorem amp_deg7_120 (X A m : Nat) (hm : 120 ≤ m) (h1699 : 1699 * (X + A) ≤ 1000 * m * A) :
    5466 * X ^ m ≤ 1000 * (X + A) ^ m := by
  refine amp_deg7_core X A m 1000 1699 5466 1000 (by omega) h1699 (by omega) ?_
  let s := m - 120
  have hs := vle2_ok s 1 lhs_120 rhs_120 chk_120
  rw [lhs_120, rhs_120, eval_p2deg7_rhs] at hs
  simp only [vev2_mul, vev2_const, vev2_pow, vev2_lin, Nat.mul_one, Nat.one_mul] at hs
  have hu : 1000 * m - 1699 = 1000 * s + 118301 := by omega
  have hm1 : m - 1 = s + 119 := by omega
  have hm2 : m - 2 = s + 118 := by omega
  have hm3 : m - 3 = s + 117 := by omega
  have hm4 : m - 4 = s + 116 := by omega
  have hm5 : m - 5 = s + 115 := by omega
  have hm6 : m - 6 = s + 114 := by omega
  have hm0 : m = s + 120 := by omega
  rw [hu, hm1, hm2, hm3, hm4, hm5, hm6, hm0]
  exact hs

theorem amp_deg7_19_29 (X A m : Nat) (hm1 : 19 ≤ m) (hm2 : m ≤ 29) (h : 1699 * (X + A) ≤ 1000 * m * A) :
    565 * X ^ m ≤ 100 * (X + A) ^ m := by
  refine amp_deg7_bernstein_eval X A m 565 100 19 29 hm1 hm2 (by decide) (by decide) h ?_
  have hs := vle2_ok (m - 19) (29 - m) lhs_b19 rhs_b19 chk_b19
  rw [lhs_b19, rhs_b19, eval_p2deg7_rhs] at hs
  simp only [vev2_mul, vev2_const, vev2_pow, vev2_lin] at hs
  exact hs

theorem amp_deg7_30_49 (X A m : Nat) (hm1 : 30 ≤ m) (hm2 : m ≤ 49) (h : 1699 * (X + A) ≤ 1000 * m * A) :
    557 * X ^ m ≤ 100 * (X + A) ^ m := by
  refine amp_deg7_bernstein_eval X A m 557 100 30 49 hm1 hm2 (by decide) (by decide) h ?_
  have hs := vle2_ok (m - 30) (49 - m) lhs_b30 rhs_b30 chk_b30
  rw [lhs_b30, rhs_b30, eval_p2deg7_rhs] at hs
  simp only [vev2_mul, vev2_const, vev2_pow, vev2_lin] at hs
  exact hs

theorem amp_deg7_50_79 (X A m : Nat) (hm1 : 50 ≤ m) (hm2 : m ≤ 79) (h : 1699 * (X + A) ≤ 1000 * m * A) :
    552 * X ^ m ≤ 100 * (X + A) ^ m := by
  refine amp_deg7_bernstein_eval X A m 552 100 50 79 hm1 hm2 (by decide) (by decide) h ?_
  have hs := vle2_ok (m - 50) (79 - m) lhs_b50 rhs_b50 chk_b50
  rw [lhs_b50, rhs_b50, eval_p2deg7_rhs] at hs
  simp only [vev2_mul, vev2_const, vev2_pow, vev2_lin] at hs
  exact hs

theorem amp_deg7_80_119 (X A m : Nat) (hm1 : 80 ≤ m) (hm2 : m ≤ 119) (h : 1699 * (X + A) ≤ 1000 * m * A) :
    5505 * X ^ m ≤ 1000 * (X + A) ^ m := by
  refine amp_deg7_bernstein_eval X A m 5505 1000 80 119 hm1 hm2 (by decide) (by decide) h ?_
  have hs := vle2_ok (m - 80) (119 - m) lhs_b80 rhs_b80 chk_b80
  rw [lhs_b80, rhs_b80, eval_p2deg7_rhs] at hs
  simp only [vev2_mul, vev2_const, vev2_pow, vev2_lin] at hs
  exact hs

-- Direct integer Picard band closing lemma + nonlinear Volterra contradiction
theorem amp_pow_direct_1000 (X A m num den : Nat)
    (hsum : num + den = 1000 * m)
    (h : num * (X + A) ≤ 1000 * m * A)
    (hpow : 592 * den ^ m ≤ 100 * (1000 * m) ^ m) :
    592 * X ^ m ≤ 100 * (X + A) ^ m := by
  have h1 : num * X ≤ den * A := by
    have ha : num * X + num * A = num * (X + A) := (Nat.mul_add num X A).symm
    have hb : num * A + den * A = 1000 * m * A := by rw [← Nat.add_mul, hsum]
    omega
  have h2 : 1000 * m * X ≤ den * (X + A) := by
    have ha : 1000 * m * X = num * X + den * X := by rw [← Nat.add_mul, hsum]
    have hb : den * (X + A) = den * X + den * A := Nat.mul_add den X A
    omega
  have hpowX : (1000 * m) ^ m * X ^ m ≤ den ^ m * (X + A) ^ m := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h2 m
  by_cases hden : den = 0
  · subst hden
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hpow
    · have hz : 1000 * m * X ≤ 0 := by simpa using h2
      have hX0 : X = 0 := by
        rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp hz) with h0 | h0
        · omega
        · exact h0
      subst hX0; rw [Nat.zero_pow hmpos, Nat.mul_zero]; exact Nat.zero_le _
  · have hden_pos : 0 < den ^ m := Nat.pow_pos (Nat.pos_of_ne_zero hden)
    have ha : den ^ m * (592 * X ^ m) ≤ den ^ m * (100 * (X + A) ^ m) := by
      calc den ^ m * (592 * X ^ m) = 592 * den ^ m * X ^ m := by grind
        _ ≤ 100 * (1000 * m) ^ m * X ^ m := Nat.mul_le_mul_right (X ^ m) hpow
        _ = 100 * ((1000 * m) ^ m * X ^ m) := by grind
        _ ≤ 100 * (den ^ m * (X + A) ^ m) := Nat.mul_le_mul_left 100 hpowX
        _ = den ^ m * (100 * (X + A) ^ m) := by grind
    exact Nat.le_of_mul_le_mul_left ha hden_pos

theorem amp_small_m_592 (X A m : Nat) (hm1 : 1 ≤ m) (hm18 : m ≤ 18)
    (h1699 : 1699 * (X + A) ≤ 1000 * m * A) :
    592 * X ^ m ≤ 100 * (X + A) ^ m := by
  by_cases hX : X = 0
  · subst hX; rw [Nat.zero_pow (by omega : 0 < m), Nat.mul_zero]; exact Nat.zero_le _
  · rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
        m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact amp_pow_direct_1000 X A 2 1699 301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 3 1699 1301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 4 1699 2301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 5 1699 3301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 6 1699 4301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 7 1699 5301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 8 1699 6301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 9 1699 7301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 10 1699 8301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 11 1699 9301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 12 1699 10301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 13 1699 11301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 14 1699 12301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 15 1699 13301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 16 1699 14301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 17 1699 15301 rfl h1699 (by decide)
    · exact amp_pow_direct_1000 X A 18 1699 16301 rfl h1699 (by decide)

theorem picard_step_id (A C X u v umv : Nat) (hCXA : C = X + A) (huv : u = v + umv) :
    (X ^ 2 * u + C * X * v) * umv + A * X * umv ^ 2 + 2 * A * u * v * X =
      (X * u + X * v) * (A * v + C * umv) := by
  subst hCXA huv; grind

theorem picard_band_close
    (m m_lo N_b K_lo A B C X Q U_gap p Cm Xm : Nat)
    (hm_lo : 1 ≤ m_lo) (_hml : m_lo ≤ m)
    (hCXA : C = X + A) (hApos : 0 < A) (hXpos : 0 < X) (hBpos : 0 < B) (hXm : 0 < Xm)
    (h1780 : 1000 * m * A ≤ 1780 * C)
    (hXC : K_lo * C ≤ 1000 * m_lo * X)
    (hPow : N_b * Xm ≤ 1000 * Cm)
    (hMono : 3560 * m_lo * 1000 ≤ 2 * K_lo * N_b)
    (hQuad : 15 * A * A ≤ 1000 * Q * B)
    (hBase : 100 * C * U_gap < 591 * B)
    (hPic : A ^ 2 * C * Xm ^ 2 * (p + B) + Q * B ^ 2 * C * Xm ^ 2 + 2 * m * A * Q * B ^ 2 * Cm * Xm ≥
      A ^ 2 * C * Cm * Xm * B + Q * B ^ 2 * X * Cm ^ 2)
    (hLast : Q * p ^ 2 + A ^ 2 * (p + B) ≤ A ^ 2 * X * U_gap)
    (hR1_pos : 1000 ^ 3 * m_lo + 3560 * 1000 * m_lo * N_b ≤ K_lo * N_b ^ 2)
    (hNp_pos : 1000 ^ 4 * m_lo ≤ 1000 ^ 3 * m_lo * N_b + 15 * (K_lo * N_b ^ 2 - 1000 ^ 3 * m_lo - 3560 * 1000 * m_lo * N_b))
    (hBandChk :
      let R1 := K_lo * N_b ^ 2 - 1000 ^ 3 * m_lo - 3560 * 1000 * m_lo * N_b
      let D_y := 1000 ^ 4 * m_lo
      let N_p := 1000 ^ 3 * m_lo * N_b + 15 * R1 - D_y
      591 * (1000 * D_y ^ 2) ≤ 100 * (15 * N_p ^ 2 + 1000 * D_y * (N_p + D_y))) :
    False := by
  let R1 := K_lo * N_b ^ 2 - 1000 ^ 3 * m_lo - 3560 * 1000 * m_lo * N_b
  let D_y := 1000 ^ 4 * m_lo
  let N_p := 1000 ^ 3 * m_lo * N_b + 15 * R1 - D_y
  have hCpos : 0 < C := by omega
  have hNp_eq : N_p + D_y = 1000 ^ 3 * m_lo * N_b + 15 * R1 := by dsimp only [N_p, D_y, R1]; omega
  have hR1_eq : R1 + 1000 ^ 3 * m_lo + 3560 * 1000 * m_lo * N_b = K_lo * N_b ^ 2 := by dsimp only [R1]; omega
  let E := 1000 * Cm - N_b * Xm
  have hE : N_b * Xm + E = 1000 * Cm := by dsimp only [E]; omega
  have h2mA : 2 * m * A * 1000 ≤ 2 * X * N_b := by
    have ha : 2 * m * A * 1000 ≤ 3560 * C := by
      have hx : 2 * m * A * 1000 = 2 * (1000 * m * A) := by grind
      have hy : 3560 * C = 2 * (1780 * C) := by grind
      calc 2 * m * A * 1000 = 2 * (1000 * m * A) := hx
        _ ≤ 2 * (1780 * C) := Nat.mul_le_mul_left 2 h1780
        _ = 3560 * C := hy.symm
    have h1 := Nat.mul_le_mul_left (1000 * m_lo) ha
    have h2 : 1000 * m_lo * (3560 * C) = (3560 * m_lo * 1000) * C := by grind
    have h3 : (2 * K_lo * N_b) * C ≤ 1000 * m_lo * (2 * X * N_b) := by
      have hxc := Nat.mul_le_mul_left (2 * N_b) hXC
      have hx1 : 2 * N_b * (K_lo * C) = (2 * K_lo * N_b) * C := by grind
      have hx2 : 2 * N_b * (1000 * m_lo * X) = 1000 * m_lo * (2 * X * N_b) := by grind
      omega
    have h4 := Nat.mul_le_mul_right C hMono
    have h5 : 1000 * m_lo * (2 * m * A * 1000) ≤ 1000 * m_lo * (2 * X * N_b) := by omega
    exact Nat.le_of_mul_le_mul_left h5 (by omega)
  have hquad_E : 2 * m * A * 1000 * (1000 * Cm) * Xm + X * N_b ^ 2 * Xm ^ 2 ≤
      X * (1000 * Cm) ^ 2 + 2 * m * A * 1000 * N_b * Xm ^ 2 := by
    rw [← hE]
    have hE_mul : E * (2 * m * A * 1000 * Xm) ≤ E * (2 * X * N_b * Xm + X * E) := by
      have ha := Nat.mul_le_mul_right Xm h2mA
      have hb : 2 * m * A * 1000 * Xm ≤ 2 * X * N_b * Xm := ha
      exact Nat.mul_le_mul_left E (by omega)
    grind
  have hPic1000 : 1000 ^ 2 * A ^ 2 * C * Xm ^ 2 * (p + B) +
      (1000 ^ 2 * C * Xm ^ 2 + 2 * m * A * 1000 * N_b * Xm ^ 2) * Q * B ^ 2 ≥
      1000 * N_b * A ^ 2 * C * Xm ^ 2 * B + X * N_b ^ 2 * Xm ^ 2 * Q * B ^ 2 := by
    have hm1000 := Nat.mul_le_mul_left (1000 ^ 2) hPic
    have h1 : 1000 ^ 2 * (A ^ 2 * C * Cm * Xm * B) ≥ 1000 * N_b * A ^ 2 * C * Xm ^ 2 * B := by
      have ha := Nat.mul_le_mul_left (1000 * A ^ 2 * C * Xm * B) hPow
      grind
    have h2 : 1000 ^ 2 * (Q * B ^ 2 * X * Cm ^ 2) = Q * B ^ 2 * (X * (1000 * Cm) ^ 2) := by grind
    have h3 : 1000 ^ 2 * (2 * m * A * Q * B ^ 2 * Cm * Xm) = Q * B ^ 2 * (2 * m * A * 1000 * (1000 * Cm) * Xm) := by grind
    have h4 := Nat.mul_le_mul_left (Q * B ^ 2) hquad_E
    grind
  have hPic_m : (1000 ^ 3 * m_lo) * A ^ 2 * C * Xm ^ 2 * (p + B) +
      (1000 ^ 3 * m_lo + 3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2 ≥
      1000 ^ 2 * m_lo * N_b * A ^ 2 * C * Xm ^ 2 * B + (K_lo * N_b ^ 2) * Q * B ^ 2 * C * Xm ^ 2 := by
    have hm := Nat.mul_le_mul_left (1000 * m_lo) hPic1000
    have h_mA : 1000 * m_lo * (2 * m * A * 1000 * N_b * Xm ^ 2 * Q * B ^ 2) ≤
        (3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2 := by
      have ha := Nat.mul_le_mul_left (1000 * m_lo * (2 * N_b * Xm ^ 2 * Q * B ^ 2)) h1780
      have hl : 1000 * m_lo * (2 * N_b * Xm ^ 2 * Q * B ^ 2) * (1000 * m * A) =
          1000 * m_lo * (2 * m * A * 1000 * N_b * Xm ^ 2 * Q * B ^ 2) := by grind
      have hr : 1000 * m_lo * (2 * N_b * Xm ^ 2 * Q * B ^ 2) * (1780 * C) =
          (3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2 := by grind
      omega
    have h_K : (K_lo * N_b ^ 2) * Q * B ^ 2 * C * Xm ^ 2 ≤
        1000 * m_lo * (X * N_b ^ 2 * Xm ^ 2 * Q * B ^ 2) := by
      have ha := Nat.mul_le_mul_left (N_b ^ 2 * Xm ^ 2 * Q * B ^ 2) hXC
      have hl : N_b ^ 2 * Xm ^ 2 * Q * B ^ 2 * (K_lo * C) =
          (K_lo * N_b ^ 2) * Q * B ^ 2 * C * Xm ^ 2 := by grind
      have hr : N_b ^ 2 * Xm ^ 2 * Q * B ^ 2 * (1000 * m_lo * X) =
          1000 * m_lo * (X * N_b ^ 2 * Xm ^ 2 * Q * B ^ 2) := by grind
      omega
    have he1 : 1000 * m_lo * (1000 ^ 2 * A ^ 2 * C * Xm ^ 2 * (p + B) +
        (1000 ^ 2 * C * Xm ^ 2 + 2 * m * A * 1000 * N_b * Xm ^ 2) * Q * B ^ 2) =
        (1000 ^ 3 * m_lo) * A ^ 2 * C * Xm ^ 2 * (p + B) +
        (1000 ^ 3 * m_lo) * Q * B ^ 2 * C * Xm ^ 2 +
        1000 * m_lo * (2 * m * A * 1000 * N_b * Xm ^ 2 * Q * B ^ 2) := by grind
    have he2 : 1000 * m_lo * (1000 * N_b * A ^ 2 * C * Xm ^ 2 * B + X * N_b ^ 2 * Xm ^ 2 * Q * B ^ 2) =
        1000 ^ 2 * m_lo * N_b * A ^ 2 * C * Xm ^ 2 * B +
        1000 * m_lo * (X * N_b ^ 2 * Xm ^ 2 * Q * B ^ 2) := by grind
    have he3 : (1000 ^ 3 * m_lo + 3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2 =
        (1000 ^ 3 * m_lo) * Q * B ^ 2 * C * Xm ^ 2 +
        (3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2 := by grind
    omega
  have hPic_c0 : (1000 ^ 3 * m_lo) * A ^ 2 * (p + B) ≥
      1000 ^ 2 * m_lo * N_b * A ^ 2 * B + R1 * Q * B ^ 2 := by
    have hmul : C * Xm ^ 2 * (1000 ^ 2 * m_lo * N_b * A ^ 2 * B + R1 * Q * B ^ 2) ≤
        C * Xm ^ 2 * ((1000 ^ 3 * m_lo) * A ^ 2 * (p + B)) := by
      have ha : (1000 ^ 3 * m_lo) * A ^ 2 * C * Xm ^ 2 * (p + B) =
          C * Xm ^ 2 * ((1000 ^ 3 * m_lo) * A ^ 2 * (p + B)) := by grind
      have hb : C * Xm ^ 2 * (1000 ^ 2 * m_lo * N_b * A ^ 2 * B + R1 * Q * B ^ 2) +
          (1000 ^ 3 * m_lo + 3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2 =
          1000 ^ 2 * m_lo * N_b * A ^ 2 * C * Xm ^ 2 * B + (K_lo * N_b ^ 2) * Q * B ^ 2 * C * Xm ^ 2 := by
        calc C * Xm ^ 2 * (1000 ^ 2 * m_lo * N_b * A ^ 2 * B + R1 * Q * B ^ 2) +
              (1000 ^ 3 * m_lo + 3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2
            = 1000 ^ 2 * m_lo * N_b * A ^ 2 * C * Xm ^ 2 * B +
              (R1 + 1000 ^ 3 * m_lo + 3560 * 1000 * m_lo * N_b) * Q * B ^ 2 * C * Xm ^ 2 := by grind
          _ = 1000 ^ 2 * m_lo * N_b * A ^ 2 * C * Xm ^ 2 * B + (K_lo * N_b ^ 2) * Q * B ^ 2 * C * Xm ^ 2 := by
              rw [hR1_eq]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hCpos (Nat.pow_pos hXm))
  have hPic_cancel : D_y * A ^ 2 * (p + B) ≥
      1000 ^ 3 * m_lo * N_b * A ^ 2 * B + 1000 * R1 * Q * B ^ 2 := by
    have hm1000 := Nat.mul_le_mul_left 1000 hPic_c0
    dsimp only [D_y]; grind
  have hQB_sub : D_y * p ≥ N_p * B := by
    have h1 : 15 * R1 * A ^ 2 * B ≤ 1000 * R1 * Q * B ^ 2 := by
      have ha := Nat.mul_le_mul_left (R1 * B) hQuad; grind
    have h2 : A ^ 2 * (N_p * B) + A ^ 2 * (D_y * B) = 1000 ^ 3 * m_lo * N_b * A ^ 2 * B + 15 * R1 * A ^ 2 * B := by
      have ha : A ^ 2 * (N_p * B) + A ^ 2 * (D_y * B) = A ^ 2 * ((N_p + D_y) * B) := by grind
      rw [ha, hNp_eq]; grind
    have h3 : D_y * A ^ 2 * (p + B) = A ^ 2 * (D_y * p) + A ^ 2 * (D_y * B) := by grind
    have h4 : A ^ 2 * (N_p * B) ≤ A ^ 2 * (D_y * p) := by omega
    exact Nat.le_of_mul_le_mul_left h4 (Nat.pow_pos hApos)
  have hfin : 1000 * D_y ^ 2 * A ^ 2 * C * U_gap > 1000 * D_y ^ 2 * A ^ 2 * X * U_gap := by
    have hUpos : 0 < U_gap := by
      by_cases hU : U_gap = 0
      · rw [hU, Nat.mul_zero] at hLast
        have hpos : 0 < A ^ 2 * (p + B) := Nat.mul_pos (Nat.pow_pos hApos) (by omega)
        omega
      · exact Nat.pos_of_ne_zero hU
    have h1 : X < C := by omega
    have h2 : 1000 * D_y ^ 2 * A ^ 2 * X < 1000 * D_y ^ 2 * A ^ 2 * C :=
      Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by dsimp only [D_y]; omega))) (Nat.pow_pos hApos))
    exact Nat.mul_lt_mul_of_pos_right h2 hUpos
  have hL_bd : A ^ 2 * B * (15 * N_p ^ 2 + 1000 * D_y * (N_p + D_y)) ≤
      1000 * D_y ^ 2 * (Q * p ^ 2 + A ^ 2 * (p + B)) := by
    have hp2 : N_p ^ 2 * B ^ 2 ≤ D_y ^ 2 * p ^ 2 := by
      have ha : (N_p * B) ^ 2 ≤ (D_y * p) ^ 2 := Nat.pow_le_pow_left hQB_sub 2
      grind
    have hQ1 : 15 * A ^ 2 * N_p ^ 2 * B ≤ 1000 * Q * (D_y ^ 2 * p ^ 2) := by
      have ha := Nat.mul_le_mul_left (N_p ^ 2 * B) hQuad
      have hb := Nat.mul_le_mul_left (1000 * Q) hp2
      grind
    have hQ2 : 1000 * D_y * (N_p + D_y) * B ≤ 1000 * D_y ^ 2 * (p + B) := by
      have ha : (N_p + D_y) * B ≤ D_y * (p + B) := by
        calc (N_p + D_y) * B = N_p * B + D_y * B := Nat.add_mul _ _ _
          _ ≤ D_y * p + D_y * B := by omega
          _ = D_y * (p + B) := (Nat.mul_add _ _ _).symm
      have hb := Nat.mul_le_mul_left (1000 * D_y) ha
      grind
    have hQ2' := Nat.mul_le_mul_left (A ^ 2) hQ2
    grind
  have hDpos : 0 < D_y := by dsimp only [D_y]; omega
  have hBase' : 100 * (1000 * D_y ^ 2 * A ^ 2 * C * U_gap) < 591 * (1000 * D_y ^ 2 * A ^ 2 * B) := by
    have h1 := Nat.mul_lt_mul_of_pos_left hBase
      (Nat.mul_pos (by decide : 0 < 1000) (Nat.mul_pos (Nat.pow_pos hDpos : 0 < D_y ^ 2) (Nat.pow_pos hApos : 0 < A ^ 2)))
    grind
  have hLast' := Nat.mul_le_mul_left (1000 * D_y ^ 2) hLast
  have h100L := Nat.mul_le_mul_left 100 hL_bd
  have h100Last := Nat.mul_le_mul_left 100 hLast'
  have h100fin := Nat.mul_lt_mul_of_pos_left hfin (by decide : 0 < 100)
  have hChain : 100 * (A ^ 2 * B * (15 * N_p ^ 2 + 1000 * D_y * (N_p + D_y))) <
      591 * (1000 * D_y ^ 2 * A ^ 2 * B) := by
    have ha : 100 * (1000 * D_y ^ 2 * (Q * p ^ 2 + A ^ 2 * (p + B))) ≤
        100 * (1000 * D_y ^ 2 * (A ^ 2 * X * U_gap)) := h100Last
    have hb : 100 * (1000 * D_y ^ 2 * (A ^ 2 * X * U_gap)) = 100 * (1000 * D_y ^ 2 * A ^ 2 * X * U_gap) := by grind
    omega
  have hBand_mul : 591 * (1000 * D_y ^ 2 * A ^ 2 * B) ≤
      100 * (A ^ 2 * B * (15 * N_p ^ 2 + 1000 * D_y * (N_p + D_y))) := by
    have hm := Nat.mul_le_mul_left (A ^ 2 * B) hBandChk
    have hl : A ^ 2 * B * (591 * (1000 * D_y ^ 2)) = 591 * (1000 * D_y ^ 2 * A ^ 2 * B) := by grind
    have hr : A ^ 2 * B * (100 * (15 * N_p ^ 2 + 1000 * D_y * (N_p + D_y))) =
        100 * (A ^ 2 * B * (15 * N_p ^ 2 + 1000 * D_y * (N_p + D_y))) := by grind
    dsimp only [R1, D_y, N_p] at hl hr ⊢
    omega
  omega

def winTailSum (δ : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, m + 1 => δ a + winTailSum δ (a + 1) m

theorem range_sum_eq_winTailSum (δ : Nat → Nat) :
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

theorem winTailSum_mono (δ : Nat → Nat) (a : Nat) :
    ∀ k j : Nat, k ≤ j → winTailSum δ a k ≤ winTailSum δ a j := by
  intro k
  induction k generalizing a with
  | zero => intro j _; simp [winTailSum]
  | succ k ih =>
    intro j hk
    cases j with
    | zero => omega
    | succ j => simp only [winTailSum]; have := ih (a + 1) j (by omega); omega

theorem window_quad_blowup_contradiction
    (δ : Nat → Nat) (d j m_step Q A B_tot C_co U_gap : Nat)
    (hm_d : m_step ≤ d) (hm_j : m_step ≤ j - 1) (hj2 : 2 ≤ j) (hm_pos : 1 ≤ m_step) (_hQ_pos : 1 ≤ Q)
    (hstep_win : ∀ a ≤ d,
      let S_win := ((List.range j).map fun i => δ (a + i)).sum
      Q * S_win * S_win + A * S_win + B_tot ≤ C_co * δ a)
    (hU_bd : ∀ i ≤ d + j - 1, δ i ≤ U_gap)
    (hBtot_pos : 0 < B_tot)
    (hAmp : 1699 * C_co ≤ 1000 * m_step * A)
    (hBase : 100 * C_co * U_gap < 591 * B_tot)
    (hQuad : 15 * A * A ≤ 1000 * Q * B_tot) :
    False := by
  by_cases hU0 : U_gap = 0
  · have h0 := hstep_win 0 (by omega)
    dsimp only at h0
    have hd0_le : δ 0 ≤ U_gap := hU_bd 0 (by omega)
    have hδ0 : δ 0 = 0 := by omega
    rw [hδ0, Nat.mul_zero] at h0; omega
  · by_cases hCA : C_co ≤ A
    · have hd := hstep_win d (Nat.le_refl d)
      dsimp only at hd
      have hδ_in_win : δ d ≤ ((List.range j).map fun i => δ (d + i)).sum := by
        have hj1 : j = (j - 1) + 1 := by omega
        rw [hj1, List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero]
        exact Nat.le_add_right _ _
      have h1 : A * δ d + B_tot ≤ Q * (((List.range j).map fun i => δ (d + i)).sum) *
          (((List.range j).map fun i => δ (d + i)).sum) +
          A * ((List.range j).map fun i => δ (d + i)).sum + B_tot := by
        have := Nat.mul_le_mul_left A hδ_in_win; omega
      have h2 : C_co * δ d ≤ A * δ d := Nat.mul_le_mul_right (δ d) hCA
      omega
    · have hAC : A < C_co := by omega
      let X := C_co - A
      have hX_pos : 0 < X := by dsimp only [X]; omega
      have hCXA : C_co = X + A := by dsimp only [X]; omega
      have hApos : 0 < A := by
        by_cases hA0 : A = 0
        · rw [hA0, Nat.mul_zero] at hAmp; omega
        · exact Nat.pos_of_ne_zero hA0
      let P : Nat → Nat := fun k => winTailSum δ (d + 1 - k) k
      have hP0 : P 0 = 0 := rfl
      have hP_step : ∀ k, k ≤ d → P (k + 1) = δ (d - k) + P k := by
        intro k hk
        dsimp only [P]
        have heq : d + 1 - (k + 1) = d - k := by omega
        have heq2 : d - k + 1 = d + 1 - k := by omega
        rw [heq]; simp only [winTailSum, heq2]
      have hwin_q : ∀ k, k ≤ d → k ≤ j - 1 → Q * P k * P k + A * P k + B_tot ≤ X * δ (d - k) := by
        intro k hk hkj
        have hst := hstep_win (d - k) (by omega)
        dsimp only at hst
        rw [range_sum_eq_winTailSum] at hst
        have h1 : winTailSum δ (d - k) (k + 1) ≤ winTailSum δ (d - k) j :=
          winTailSum_mono δ (d - k) (k + 1) j (by omega)
        have h2 : winTailSum δ (d - k) (k + 1) = δ (d - k) + P k := by
          rw [← hP_step k hk]; dsimp only [P]; congr 1; omega
        let S_k := winTailSum δ (d - k) j
        have hle_S : δ (d - k) + P k ≤ S_k := by rw [← h2]; exact h1
        have hsq : Q * P k * P k ≤ Q * S_k * S_k := by
          have ha : P k ≤ S_k := by omega
          have hb := Nat.mul_le_mul ha ha
          have hc := Nat.mul_le_mul_left Q hb
          grind
        have hlin : A * (δ (d - k) + P k) ≤ A * S_k := Nat.mul_le_mul_left A hle_S
        have h3 : Q * P k * P k + A * (δ (d - k) + P k) + B_tot ≤ C_co * δ (d - k) := by
          change Q * S_k * S_k + A * S_k + B_tot ≤ C_co * δ (d - k) at hst
          omega
        rw [hCXA, Nat.add_mul, Nat.mul_add] at h3
        omega
      let Y : Nat → Nat := fun k => A * P k + B_tot
      have hind : ∀ k, k ≤ m_step → C_co ^ k * B_tot ≤ X ^ k * Y k := by
        intro k
        induction k with
        | zero => intro _; simp [Y, hP0]
        | succ k ih =>
          intro hk
          have ih' := ih (by omega)
          have hw := hwin_q k (by omega) (by omega)
          have hw_lin : Y k ≤ X * δ (d - k) := by dsimp only [Y]; omega
          have hmul : C_co ^ (k + 1) * B_tot = C_co * (C_co ^ k * B_tot) := by
            rw [Nat.pow_succ, Nat.mul_comm (C_co ^ k) C_co, Nat.mul_assoc]
          rw [hmul]
          have h1 : C_co * (C_co ^ k * B_tot) ≤ (X + A) * (X ^ k * Y k) := by
            rw [← hCXA]; exact Nat.mul_le_mul_left C_co ih'
          have hxp : X ^ (k + 1) = X * X ^ k := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
          have hexp1 : (X + A) * (X ^ k * Y k) = X ^ (k + 1) * Y k + A * X ^ k * Y k := by rw [hxp]; grind
          have hexp2 : X ^ (k + 1) * Y k + A * X ^ k * (X * δ (d - k)) = X ^ (k + 1) * (A * (δ (d - k) + P k) + B_tot) := by
            dsimp only [Y]; rw [hxp]; grind
          have h3 := Nat.mul_le_mul_left (A * X ^ k) hw_lin
          have hexp3 : A * X ^ k * (A * P k + B_tot) = A * X ^ k * Y k := rfl
          have hexp4 : A * X ^ k * (X * δ (d - k)) + X ^ (k + 1) * Y k = X ^ (k + 1) * Y (k + 1) := by
            dsimp only [Y]; rw [hP_step k (by omega), Nat.add_comm]; exact hexp2
          omega
      have hXU_lt : 100 * X * U_gap < 591 * B_tot := by
        have hle : 100 * X * U_gap ≤ 100 * C_co * U_gap :=
          Nat.mul_le_mul_right U_gap (Nat.mul_le_mul_left 100 (by omega : X ≤ C_co))
        omega
      have hclose_lin : 592 * X ^ m_step ≤ 100 * C_co ^ m_step → False := fun hamp_pow => by
        have hlast := hind m_step (Nat.le_refl m_step)
        have hw_last := hwin_q m_step hm_d hm_j
        have hdu : δ (d - m_step) ≤ U_gap := hU_bd (d - m_step) (by omega)
        have hY_last : Y m_step ≤ X * U_gap := by
          have ha : X * δ (d - m_step) ≤ X * U_gap := Nat.mul_le_mul_left X hdu
          dsimp only [Y]; omega
        have hXpow_pos : 0 < X ^ m_step := Nat.pow_pos hX_pos
        have hcomb1 : 592 * (X ^ m_step * B_tot) ≤ 100 * (C_co ^ m_step * B_tot) := by
          have h := Nat.mul_le_mul_right B_tot hamp_pow; grind
        have hcomb2 : 100 * (X ^ m_step * Y m_step) < X ^ m_step * (591 * B_tot) := by
          have ha := Nat.mul_le_mul_left (100 * X ^ m_step) hY_last
          have hp : 100 * X ^ m_step * (X * U_gap) = X ^ m_step * (100 * X * U_gap) := by grind
          have hlt := Nat.mul_lt_mul_of_pos_left hXU_lt hXpow_pos
          have hb : 100 * (X ^ m_step * Y m_step) ≤ X ^ m_step * (100 * X * U_gap) := by
            calc 100 * (X ^ m_step * Y m_step)
                = 100 * X ^ m_step * Y m_step := (Nat.mul_assoc _ _ _).symm
              _ ≤ 100 * X ^ m_step * (X * U_gap) := ha
              _ = X ^ m_step * (100 * X * U_gap) := hp
          exact Nat.lt_of_le_of_lt hb hlt
        have hx100 : 100 * (C_co ^ m_step * B_tot) ≤ 100 * (X ^ m_step * Y m_step) := Nat.mul_le_mul_left 100 hlast
        have hx591 : X ^ m_step * (591 * B_tot) = 591 * (X ^ m_step * B_tot) := by grind
        omega
      by_cases hm18 : m_step ≤ 18
      · refine hclose_lin ?_
        rw [hCXA]
        exact amp_small_m_592 X A m_step hm_pos hm18 (by rw [← hCXA]; exact hAmp)
      · have hm19 : 19 ≤ m_step := by omega
        by_cases h1780 : 1780 * C_co ≤ 1000 * m_step * A
        · refine hclose_lin ?_
          rw [hCXA]
          exact amp_deg7_1780 X A m_step hm19 (by rw [← hCXA]; exact h1780)
        · have h1780_lt : 1000 * m_step * A ≤ 1780 * C_co := by omega
          have hPic_k : ∀ k, k ≤ m_step →
              A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k +
              2 * k * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step ≥
              A ^ 2 * C_co ^ m_step * X ^ m_step * B_tot +
              Q * B_tot ^ 2 * C_co ^ (m_step - k) * X ^ (m_step - k) *
                (if k = 0 then 0 else (X * C_co ^ (k - 1) + X ^ k) * (C_co ^ k - X ^ k)) := by
            intro k
            induction k with
            | zero =>
              intro _
              simp [Y, hP0]
            | succ k ih =>
              intro hk
              have ih' := ih (by omega)
              have hw := hwin_q k (by omega) (by omega)
              have hP_lb : (C_co ^ k - X ^ k) * B_tot ≤ X ^ k * A * P k := by
                have hk_in := hind k (by omega)
                have hXleC : X ^ k ≤ C_co ^ k := Nat.pow_le_pow_left (by omega) k
                dsimp only [Y] at hk_in
                have h1 : (C_co ^ k - X ^ k) * B_tot + X ^ k * B_tot = C_co ^ k * B_tot := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hXleC]
                have h2 : X ^ k * (A * P k + B_tot) = X ^ k * A * P k + X ^ k * B_tot := by grind
                omega
              have hstep_Y : X * Y (k + 1) ≥ C_co * Y k + Q * A * P k ^ 2 := by
                have hAδ : A * (Q * P k * P k + A * P k + B_tot) ≤ A * (X * δ (d - k)) := Nat.mul_le_mul_left A hw
                dsimp only [Y]
                rw [hP_step k (by omega)]
                rw [hCXA]
                grind
              have hstep_AY : A * X * Y (k + 1) ≥ A * C_co * Y k + Q * (A * P k) ^ 2 := by
                have ha := Nat.mul_le_mul_left A hstep_Y
                grind
              have hm_k1 : m_step - k = (m_step - (k + 1)) + 1 := by omega
              have hmk1 : m_step + (k + 1) = (m_step + k) + 1 := by omega
              have hm_sub : m_step - (k + 1) + 1 = m_step - k := by omega
              have hXm_sub : m_step + k = (m_step - k) + 2 * k := by omega
              let Cp := C_co ^ (m_step - (k + 1))
              let Xp := X ^ (m_step - (k + 1))
              have hCp_mul : C_co ^ (m_step - k) = Cp * C_co := by
                rw [hm_k1, Nat.pow_succ]
              have hXp_mul : X ^ (m_step - k) = Xp * X := by
                rw [hm_k1, Nat.pow_succ]
              have hXmk : X ^ (m_step + k) = Xp * X * X ^ (2 * k) := by
                calc X ^ (m_step + k) = X ^ (m_step - k) * X ^ (2 * k) := by rw [← Nat.pow_add, hXm_sub]
                  _ = Xp * X * X ^ (2 * k) := by rw [hXp_mul]
              have hStep_T : A ^ 2 * C_co ^ (m_step - (k + 1)) * X ^ (m_step + (k + 1)) * Y (k + 1) ≥
                  A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k +
                  A * Q * B_tot ^ 2 * Cp * Xp * X * (C_co ^ k - X ^ k) ^ 2 := by
                have ha := Nat.mul_le_mul_left (A * Cp * X ^ (m_step + k)) hstep_AY
                have hX2k : (X ^ k * A * P k) ^ 2 = X ^ (2 * k) * (A * P k) ^ 2 := by
                  have h1 : (X ^ k) ^ 2 = X ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm k 2]
                  grind
                have hQ_sq : (C_co ^ k - X ^ k) ^ 2 * B_tot ^ 2 ≤ X ^ (2 * k) * (A * P k) ^ 2 := by
                  have hb := Nat.pow_le_pow_left hP_lb 2
                  rw [Nat.mul_pow, hX2k] at hb
                  exact hb
                have h1 : A * Cp * X ^ (m_step + k) * (A * X * Y (k + 1)) =
                    A ^ 2 * Cp * X ^ (m_step + (k + 1)) * Y (k + 1) := by
                  rw [hmk1, Nat.pow_succ]; grind
                have h2 : A * Cp * X ^ (m_step + k) * (A * C_co * Y k) =
                    A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k := by
                  rw [hCp_mul]; grind
                have h3 : A * Cp * X ^ (m_step + k) * (Q * (A * P k) ^ 2) =
                    A * Q * Cp * Xp * X * (X ^ (2 * k) * (A * P k) ^ 2) := by
                  rw [hXmk]; grind
                have hle := Nat.mul_le_mul_left (A * Q * Cp * Xp * X) hQ_sq
                have h4 : A * Q * Cp * Xp * X * ((C_co ^ k - X ^ k) ^ 2 * B_tot ^ 2) =
                    A * Q * B_tot ^ 2 * Cp * Xp * X * (C_co ^ k - X ^ k) ^ 2 := by grind
                have h5 : A * Cp * X ^ (m_step + k) * (A * C_co * Y k + Q * (A * P k) ^ 2) =
                    A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k +
                    A * Q * Cp * Xp * X * (X ^ (2 * k) * (A * P k) ^ 2) := by
                  rw [Nat.mul_add, h2, h3]
                calc A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k +
                      A * Q * B_tot ^ 2 * Cp * Xp * X * (C_co ^ k - X ^ k) ^ 2
                    = A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k +
                      A * Q * Cp * Xp * X * ((C_co ^ k - X ^ k) ^ 2 * B_tot ^ 2) := by rw [h4]
                  _ ≤ A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k +
                      A * Q * Cp * Xp * X * (X ^ (2 * k) * (A * P k) ^ 2) := Nat.add_le_add_left hle _
                  _ = A * Cp * X ^ (m_step + k) * (A * C_co * Y k + Q * (A * P k) ^ 2) := h5.symm
                  _ ≤ A * Cp * X ^ (m_step + k) * (A * X * Y (k + 1)) := ha
                  _ = A ^ 2 * Cp * X ^ (m_step + (k + 1)) * Y (k + 1) := h1
                  _ = A ^ 2 * C_co ^ (m_step - (k + 1)) * X ^ (m_step + (k + 1)) * Y (k + 1) := rfl
              have hC_m1 : C_co ^ (m_step - 1) = Cp * C_co ^ k := by
                rw [← Nat.pow_add]; congr 1; omega
              have hX_m : X ^ m_step = Xp * X ^ (k + 1) := by
                rw [← Nat.pow_add]; congr 1; omega
              have hk0 : k = 0 ∨ 1 ≤ k := by omega
              rcases hk0 with rfl | hk1
              · have h01 : ¬ ((1 : Nat) = 0) := by decide
                simp only [h01, Nat.zero_add, Nat.add_zero, Nat.sub_self, Nat.pow_zero, Nat.mul_one, ↓reduceIte,
                    Nat.mul_zero, Nat.zero_mul, Nat.sub_zero, Nat.pow_one] at ih' hStep_T ⊢
                have hY0 : Y 0 = B_tot := by simp [Y, hP0]
                rw [hY0] at hStep_T
                simp only [Nat.zero_pow (by decide : 0 < 2), Nat.mul_zero, Nat.add_zero] at hStep_T
                have hx1 : (X + X) * (C_co - X) = 2 * A * X := by
                  have hCX : C_co - X = A := by omega
                  rw [hCX]; grind
                have h3 : Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ (m_step - 1) * ((X + X) * (C_co - X)) =
                    2 * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step := by
                  have h5 : X ^ m_step = X ^ (m_step - 1) * X := by simpa [Xp] using hX_m
                  rw [hx1, h5]; grind
                rw [h3]
                exact Nat.add_le_add_right hStep_T _
              · have hk1_ne : k ≠ 0 := by omega
                have hk1'_ne : k + 1 ≠ 0 := by omega
                simp only [hk1_ne, hk1'_ne, ↓reduceIte] at ih' hStep_T ⊢
                have hC_k : C_co ^ k = C_co ^ (k - 1) * C_co := by
                  calc C_co ^ k = C_co ^ ((k - 1) + 1) := by congr 1; omega
                    _ = C_co ^ (k - 1) * C_co := Nat.pow_succ _ _
                have hX_le : X ^ k ≤ C_co ^ k := Nat.pow_le_pow_left (by omega) k
                let umv := C_co ^ k - X ^ k
                have humv : C_co ^ k = X ^ k + umv := by dsimp only [umv]; omega
                have hid := picard_step_id A C_co X (C_co ^ k) (X ^ k) umv hCXA humv
                have hid_sub : C_co ^ (k + 1) - X ^ (k + 1) = A * X ^ k + C_co * umv := by
                  have hC1 : C_co ^ (k + 1) = C_co * C_co ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
                  have hX1 : X ^ (k + 1) = X * X ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
                  rw [hC1, hX1, humv, hCXA]
                  have he1 : (X + A) * (X ^ k + umv) = X * X ^ k + (A * X ^ k + (X + A) * umv) := by grind
                  rw [he1]; exact Nat.add_sub_cancel_left _ _
                have hid_lhs : C_co * X * (X * C_co ^ (k - 1) + X ^ k) =
                    X ^ 2 * C_co ^ k + C_co * X * X ^ k := by
                  rw [hC_k]; grind
                have hid_rhs : X * C_co ^ k + X ^ (k + 1) = X * C_co ^ k + X * X ^ k := by
                  rw [Nat.pow_succ, Nat.mul_comm (X ^ k) X]
                rw [Nat.add_sub_cancel, hid_sub, hid_rhs, ← hid]
                have hterm1 : Q * B_tot ^ 2 * C_co ^ (m_step - k) * X ^ (m_step - k) *
                    ((X * C_co ^ (k - 1) + X ^ k) * (C_co ^ k - X ^ k)) =
                    Q * B_tot ^ 2 * Cp * Xp * ((X ^ 2 * C_co ^ k + C_co * X * X ^ k) * umv) := by
                  rw [hCp_mul, hXp_mul]; dsimp only [umv]; grind
                have hterm2 : Q * B_tot ^ 2 * Cp * Xp * (A * X * umv ^ 2) =
                    A * Q * B_tot ^ 2 * Cp * Xp * X * (C_co ^ k - X ^ k) ^ 2 := by
                  dsimp only [umv]; grind
                have hterm3 : Q * B_tot ^ 2 * Cp * Xp * (2 * A * C_co ^ k * X ^ k * X) =
                    2 * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step := by
                  rw [hC_m1, hX_m, Nat.pow_succ]; grind
                have h2k : 2 * (k + 1) * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step =
                    2 * k * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step +
                    2 * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step := by grind
                have h_add_term : Q * B_tot ^ 2 * Cp * Xp *
                    ((X ^ 2 * C_co ^ k + C_co * X * X ^ k) * umv + A * X * umv ^ 2 + 2 * A * C_co ^ k * X ^ k * X) =
                    Q * B_tot ^ 2 * C_co ^ (m_step - k) * X ^ (m_step - k) * ((X * C_co ^ (k - 1) + X ^ k) * (C_co ^ k - X ^ k)) +
                    A * Q * B_tot ^ 2 * Cp * Xp * X * (C_co ^ k - X ^ k) ^ 2 +
                    2 * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step := by
                  simp only [Nat.mul_add, hterm1, hterm2, hterm3]
                dsimp only [Cp, Xp] at hStep_T h_add_term
                rw [h2k, h_add_term]
                have ih'' : A ^ 2 * C_co ^ m_step * X ^ m_step * B_tot +
                    Q * B_tot ^ 2 * C_co ^ (m_step - k) * X ^ (m_step - k) * ((X * C_co ^ (k - 1) + X ^ k) * (C_co ^ k - X ^ k)) ≤
                    A ^ 2 * C_co ^ (m_step - k) * X ^ (m_step + k) * Y k +
                    2 * k * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step := by
                  simpa [Nat.mul_assoc] using ih'
                omega
          -- Evaluate hPic_k at m_step and multiply by C_co:
          have hPic_m := hPic_k m_step (Nat.le_refl m_step)
          have hm0_ne : m_step ≠ 0 := by omega
          simp only [hm0_ne, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hPic_m
          have h2m : m_step + m_step = 2 * m_step := by omega
          have hXm2 : X ^ (2 * m_step) = (X ^ m_step) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
          have hCm_mul : C_co * C_co ^ (m_step - 1) = C_co ^ m_step := by
            calc C_co * C_co ^ (m_step - 1) = C_co ^ (m_step - 1) * C_co := Nat.mul_comm _ _
              _ = C_co ^ ((m_step - 1) + 1) := (Nat.pow_succ _ _).symm
              _ = C_co ^ m_step := by congr 1; omega
          have hC_le_m : X ^ m_step ≤ C_co ^ m_step := Nat.pow_le_pow_left (by omega) m_step
          have hPic_fin : A ^ 2 * C_co * (X ^ m_step) ^ 2 * (A * P m_step + B_tot) +
              Q * B_tot ^ 2 * C_co * (X ^ m_step) ^ 2 + 2 * m_step * A * Q * B_tot ^ 2 * C_co ^ m_step * X ^ m_step ≥
              A ^ 2 * C_co * C_co ^ m_step * X ^ m_step * B_tot + Q * B_tot ^ 2 * X * (C_co ^ m_step) ^ 2 := by
            have hc := Nat.mul_le_mul_left C_co hPic_m
            have hC2m : (C_co ^ m_step) ^ 2 = C_co ^ m_step * C_co ^ m_step := Nat.pow_two _
            have hX2m : (X ^ m_step) ^ 2 = X ^ m_step * X ^ m_step := Nat.pow_two _
            have hgeom : C_co * ((X * C_co ^ (m_step - 1) + X ^ m_step) * (C_co ^ m_step - X ^ m_step)) +
                C_co * (X ^ m_step) ^ 2 ≥ X * (C_co ^ m_step) ^ 2 := by
              have h1 : C_co * (X * C_co ^ (m_step - 1) + X ^ m_step) = X * C_co ^ m_step + C_co * X ^ m_step := by
                rw [Nat.mul_add, Nat.mul_left_comm C_co X, hCm_mul]
              rw [← Nat.mul_assoc, h1]
              let Cm := C_co ^ m_step
              let Xm := X ^ m_step
              let um := Cm - Xm
              have hum : Xm + um = Cm := Nat.add_sub_of_le hC_le_m
              have hA1 : (X * Cm + C_co * Xm) * um + C_co * Xm ^ 2 =
                  X * Cm * um + C_co * Xm * Cm := by
                calc (X * Cm + C_co * Xm) * um + C_co * Xm ^ 2
                    = X * Cm * um + C_co * Xm * um + C_co * (Xm * Xm) := by rw [Nat.add_mul, hX2m]
                  _ = X * Cm * um + C_co * Xm * um + C_co * Xm * Xm := by rw [← Nat.mul_assoc C_co Xm Xm]
                  _ = X * Cm * um + (C_co * Xm * um + C_co * Xm * Xm) := Nat.add_assoc _ _ _
                  _ = X * Cm * um + C_co * Xm * (um + Xm) := by rw [← Nat.mul_add]
                  _ = X * Cm * um + C_co * Xm * Cm := by rw [Nat.add_comm um Xm, hum]
              have hA2 : X * Xm * Cm ≤ C_co * Xm * Cm :=
                Nat.mul_le_mul_right Cm (Nat.mul_le_mul_right Xm (by omega : X ≤ C_co))
              have hA3 : X * Cm * um + X * Xm * Cm = X * Cm ^ 2 := by
                calc X * Cm * um + X * Xm * Cm = X * Cm * um + X * Cm * Xm := by rw [Nat.mul_right_comm X Xm Cm]
                  _ = X * Cm * (um + Xm) := (Nat.mul_add _ _ _).symm
                  _ = X * Cm * Cm := by rw [Nat.add_comm um Xm, hum]
                  _ = X * Cm ^ 2 := by rw [Nat.mul_assoc, ← hC2m]
              calc X * Cm ^ 2 = X * Cm * um + X * Xm * Cm := hA3.symm
                _ ≤ X * Cm * um + C_co * Xm * Cm := Nat.add_le_add_left hA2 _
                _ = (X * Cm + C_co * Xm) * um + C_co * Xm ^ 2 := hA1.symm
            have h1 : C_co * (A ^ 2 * X ^ (m_step + m_step) * Y m_step +
                2 * m_step * A * Q * B_tot ^ 2 * C_co ^ (m_step - 1) * X ^ m_step) =
                A ^ 2 * C_co * (X ^ m_step) ^ 2 * (A * P m_step + B_tot) +
                2 * m_step * A * Q * B_tot ^ 2 * C_co ^ m_step * X ^ m_step := by
              rw [h2m, hXm2]; dsimp only [Y]; grind
            have h2 := Nat.mul_le_mul_left (Q * B_tot ^ 2) hgeom
            have h2' : Q * B_tot ^ 2 * (C_co * ((X * C_co ^ (m_step - 1) + X ^ m_step) * (C_co ^ m_step - X ^ m_step))) +
                Q * B_tot ^ 2 * C_co * (X ^ m_step) ^ 2 ≥ Q * B_tot ^ 2 * X * (C_co ^ m_step) ^ 2 := by
              rw [Nat.mul_add] at h2
              have h2a : Q * B_tot ^ 2 * (C_co * (X ^ m_step) ^ 2) = Q * B_tot ^ 2 * C_co * (X ^ m_step) ^ 2 :=
                (Nat.mul_assoc _ _ _).symm
              have h2b : Q * B_tot ^ 2 * (X * (C_co ^ m_step) ^ 2) = Q * B_tot ^ 2 * X * (C_co ^ m_step) ^ 2 :=
                (Nat.mul_assoc _ _ _).symm
              rw [h2a, h2b] at h2; exact h2
            have h3 : C_co * (A ^ 2 * C_co ^ m_step * X ^ m_step * B_tot +
                Q * B_tot ^ 2 * ((X * C_co ^ (m_step - 1) + X ^ m_step) * (C_co ^ m_step - X ^ m_step))) =
                A ^ 2 * C_co * C_co ^ m_step * X ^ m_step * B_tot +
                Q * B_tot ^ 2 * (C_co * ((X * C_co ^ (m_step - 1) + X ^ m_step) * (C_co ^ m_step - X ^ m_step))) := by
              grind
            rw [h1, h3] at hc
            omega
          have hLast : Q * (A * P m_step) ^ 2 + A ^ 2 * (A * P m_step + B_tot) ≤ A ^ 2 * X * U_gap := by
            have hw := hwin_q m_step hm_d hm_j
            have hdu : δ (d - m_step) ≤ U_gap := hU_bd (d - m_step) (by omega)
            have ha := Nat.mul_le_mul_left (A ^ 2) (Nat.le_trans hw (Nat.mul_le_mul_left X hdu))
            calc Q * (A * P m_step) ^ 2 + A ^ 2 * (A * P m_step + B_tot)
                = A ^ 2 * (Q * P m_step * P m_step + A * P m_step + B_tot) := by grind
              _ ≤ A ^ 2 * (X * U_gap) := ha
              _ = A ^ 2 * X * U_gap := (Nat.mul_assoc _ _ _).symm
          have hXmp : 0 < X ^ m_step := Nat.pow_pos hX_pos
          have hXC_gen : ∀ m_lo : Nat, m_lo ≤ m_step → 1000 * m_lo > 1780 →
              (1000 * m_lo - 1780) * C_co ≤ 1000 * m_lo * X := fun m_lo hml hmgt => by
            have h1 : 1000 * m_lo * A ≤ 1000 * m_step * A := Nat.mul_le_mul_right A (Nat.mul_le_mul_left 1000 hml)
            have h2 : 1000 * m_lo * A ≤ 1780 * C_co := Nat.le_trans h1 h1780_lt
            have h3 : (1000 * m_lo - 1780) * C_co + 1780 * C_co = 1000 * m_lo * C_co := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have h4 : 1000 * m_lo * C_co = 1000 * m_lo * X + 1000 * m_lo * A := by
              rw [hCXA, Nat.mul_add]
            omega
          by_cases hm29 : m_step ≤ 29
          · exact picard_band_close m_step 19 5650 17220 A B_tot C_co X Q U_gap (A * P m_step) (C_co ^ m_step) (X ^ m_step)
              (by decide) hm19 hCXA hApos hX_pos hBtot_pos hXmp h1780_lt (hXC_gen 19 hm19 (by decide))
              (by have h := amp_deg7_19_29 X A m_step hm19 hm29 (by rw [← hCXA]; exact hAmp); rw [← hCXA] at h; omega)
              (by decide) hQuad hBase hPic_fin hLast (by decide) (by decide) (by decide)
          · by_cases hm49 : m_step ≤ 49
            · exact picard_band_close m_step 30 5570 28220 A B_tot C_co X Q U_gap (A * P m_step) (C_co ^ m_step) (X ^ m_step)
                (by decide) (by omega) hCXA hApos hX_pos hBtot_pos hXmp h1780_lt (hXC_gen 30 (by omega) (by decide))
                (by have h := amp_deg7_30_49 X A m_step (by omega) hm49 (by rw [← hCXA]; exact hAmp); rw [← hCXA] at h; omega)
                (by decide) hQuad hBase hPic_fin hLast (by decide) (by decide) (by decide)
            · by_cases hm79 : m_step ≤ 79
              · exact picard_band_close m_step 50 5520 48220 A B_tot C_co X Q U_gap (A * P m_step) (C_co ^ m_step) (X ^ m_step)
                  (by decide) (by omega) hCXA hApos hX_pos hBtot_pos hXmp h1780_lt (hXC_gen 50 (by omega) (by decide))
                  (by have h := amp_deg7_50_79 X A m_step (by omega) hm79 (by rw [← hCXA]; exact hAmp); rw [← hCXA] at h; omega)
                  (by decide) hQuad hBase hPic_fin hLast (by decide) (by decide) (by decide)
              · by_cases hm119 : m_step ≤ 119
                · exact picard_band_close m_step 80 5505 78220 A B_tot C_co X Q U_gap (A * P m_step) (C_co ^ m_step) (X ^ m_step)
                    (by decide) (by omega) hCXA hApos hX_pos hBtot_pos hXmp h1780_lt (hXC_gen 80 (by omega) (by decide))
                    (by have h := amp_deg7_80_119 X A m_step (by omega) hm119 (by rw [← hCXA]; exact hAmp); rw [← hCXA] at h; exact h)
                    (by decide) hQuad hBase hPic_fin hLast (by decide) (by decide) (by decide)
                · exact picard_band_close m_step 120 5466 118220 A B_tot C_co X Q U_gap (A * P m_step) (C_co ^ m_step) (X ^ m_step)
                    (by decide) (by omega) hCXA hApos hX_pos hBtot_pos hXmp h1780_lt (hXC_gen 120 (by omega) (by decide))
                    (by have h := amp_deg7_120 X A m_step (by omega) (by rw [← hCXA]; exact hAmp); rw [← hCXA] at h; exact h)
                    (by decide) hQuad hBase hPic_fin hLast (by decide) (by decide) (by decide)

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
              exact Nat.mul_left_comm _ _ _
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

def lAdd {α : Type} (add : α → α → α) : List α → List α → List α
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => add a b :: lAdd add as bs

def lScale {α : Type} (mul : α → α → α) (a : α) : List α → List α
  | [] => []
  | b :: bs => mul a b :: lScale mul a bs

def lMul {α : Type} (zero : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: as, bs => lAdd add (lScale mul a bs) (zero :: lMul zero add mul as bs)

def lLe {α : Type} (zero : α) (le : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | a :: as, [] => le a zero && lLe zero le as []
  | a :: as, b :: bs => le a b && lLe zero le as bs

def lLt {α : Type} (zero : α) (le lt : α → α → Bool) : List α → List α → Bool
  | [], [] => false
  | [], b :: _ => lt zero b
  | _ :: _, [] => false
  | a :: as, b :: bs => lt a b && lLe zero le as bs

def lEval {α : Type} (ev : α → Nat) (x : Nat) : List α → Nat
  | [] => 0
  | a :: as => ev a + x * lEval ev x as

theorem lEval_lAdd {α : Type} (ev : α → Nat) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (x : Nat) :
    ∀ p q : List α, lEval ev x (lAdd add p q) = lEval ev x p + lEval ev x q
  | [], _ => by simp [lAdd, lEval]
  | _ :: _, [] => by simp [lAdd, lEval]
  | a :: as, b :: bs => by
    simp only [lAdd, lEval]
    rw [hadd a b, lEval_lAdd ev add hadd x as bs, Nat.mul_add]
    omega

theorem lEval_lScale {α : Type} (ev : α → Nat) (mul : α → α → α)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : Nat) (a : α) :
    ∀ bs : List α, lEval ev x (lScale mul a bs) = ev a * lEval ev x bs
  | [] => by simp [lScale, lEval]
  | b :: bs => by
    simp only [lScale, lEval]
    rw [hmul a b, lEval_lScale ev mul hmul x a bs, Nat.mul_add]
    have h1 : x * (ev a * lEval ev x bs) = ev a * (x * lEval ev x bs) := by rw [Nat.mul_left_comm]
    omega

theorem lEval_lMul {α : Type} (ev : α → Nat) (zero : α) (add mul : α → α → α)
    (hz : ev zero = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (x : Nat) :
    ∀ p q : List α, lEval ev x (lMul zero add mul p q) = lEval ev x p * lEval ev x q
  | [], _ => by simp [lMul, lEval]
  | a :: as, bs => by
    simp only [lMul]
    rw [lEval_lAdd ev add hadd x, lEval_lScale ev mul hmul x]
    simp only [lEval, hz, Nat.zero_add]
    rw [lEval_lMul ev zero add mul hz hadd hmul x as bs, Nat.add_mul, Nat.mul_assoc]

theorem lLe_sound {α : Type} (ev : α → Nat) (zero : α) (le : α → α → Bool)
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

theorem lLt_sound {α : Type} (ev : α → Nat) (zero : α) (le lt : α → α → Bool)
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

abbrev P0 := Nat
abbrev P1 := List P0
abbrev P2 := List P1
abbrev P3 := List P2
abbrev P4 := List P3
abbrev P5 := List P4

def le0 := Nat.ble
def lt0 (a b : Nat) := Nat.ble (a + 1) b

def z1 : P1 := []
def add1 := lAdd Nat.add
def mul1 := lMul 0 Nat.add Nat.mul
def le1 := lLe 0 le0
def lt1 := lLt 0 le0 lt0
def ev1 (x0 : Nat) := lEval id x0

def z2 : P2 := []
def add2 := lAdd add1
def mul2 := lMul z1 add1 mul1
def le2 := lLe z1 le1
def lt2 := lLt z1 le1 lt1
def ev2 (x0 x1 : Nat) := lEval (ev1 x0) x1

def z3 : P3 := []
def add3 := lAdd add2
def mul3 := lMul z2 add2 mul2
def le3 := lLe z2 le2
def lt3 := lLt z2 le2 lt2
def ev3 (x0 x1 x2 : Nat) := lEval (ev2 x0 x1) x2

def z4 : P4 := []
def add4 := lAdd add3
def mul4 := lMul z3 add3 mul3
def le4 := lLe z3 le3
def lt4 := lLt z3 le3 lt3
def ev4 (x0 x1 x2 x3 : Nat) := lEval (ev3 x0 x1 x2) x3

def add5 := lAdd add4
def mul5 := lMul z4 add4 mul4
def le5 := lLe z4 le4
def lt5 := lLt z4 le4 lt4
def ev5 (x0 x1 x2 x3 x4 : Nat) := lEval (ev4 x0 x1 x2 x3) x4

theorem ev1_add (x0 : Nat) (a b : P1) : ev1 x0 (add1 a b) = ev1 x0 a + ev1 x0 b :=
  lEval_lAdd id Nat.add (fun _ _ => rfl) x0 a b
theorem ev1_mul (x0 : Nat) (a b : P1) : ev1 x0 (mul1 a b) = ev1 x0 a * ev1 x0 b :=
  lEval_lMul id 0 Nat.add Nat.mul rfl (fun _ _ => rfl) (fun _ _ => rfl) x0 a b
theorem le1_ok (x0 : Nat) (a b : P1) : le1 a b = true → ev1 x0 a ≤ ev1 x0 b :=
  lLe_sound id 0 le0 rfl (fun _ _ h => Nat.ble_eq.mp h) x0 a b
theorem lt1_ok (x0 : Nat) (a b : P1) : lt1 a b = true → ev1 x0 a < ev1 x0 b :=
  lLt_sound id 0 le0 lt0 rfl (fun _ _ h => Nat.ble_eq.mp h) (fun _ _ h => Nat.ble_eq.mp h) x0 a b

theorem ev2_add (x0 x1 : Nat) (a b : P2) : ev2 x0 x1 (add2 a b) = ev2 x0 x1 a + ev2 x0 x1 b :=
  lEval_lAdd (ev1 x0) add1 (ev1_add x0) x1 a b
theorem ev2_mul (x0 x1 : Nat) (a b : P2) : ev2 x0 x1 (mul2 a b) = ev2 x0 x1 a * ev2 x0 x1 b :=
  lEval_lMul (ev1 x0) z1 add1 mul1 rfl (ev1_add x0) (ev1_mul x0) x1 a b
theorem le2_ok (x0 x1 : Nat) (a b : P2) : le2 a b = true → ev2 x0 x1 a ≤ ev2 x0 x1 b :=
  lLe_sound (ev1 x0) z1 le1 rfl (le1_ok x0) x1 a b
theorem lt2_ok (x0 x1 : Nat) (a b : P2) : lt2 a b = true → ev2 x0 x1 a < ev2 x0 x1 b :=
  lLt_sound (ev1 x0) z1 le1 lt1 rfl (le1_ok x0) (lt1_ok x0) x1 a b

theorem ev3_add (x0 x1 x2 : Nat) (a b : P3) : ev3 x0 x1 x2 (add3 a b) = ev3 x0 x1 x2 a + ev3 x0 x1 x2 b :=
  lEval_lAdd (ev2 x0 x1) add2 (ev2_add x0 x1) x2 a b
theorem ev3_mul (x0 x1 x2 : Nat) (a b : P3) : ev3 x0 x1 x2 (mul3 a b) = ev3 x0 x1 x2 a * ev3 x0 x1 x2 b :=
  lEval_lMul (ev2 x0 x1) z2 add2 mul2 rfl (ev2_add x0 x1) (ev2_mul x0 x1) x2 a b
theorem le3_ok (x0 x1 x2 : Nat) (a b : P3) : le3 a b = true → ev3 x0 x1 x2 a ≤ ev3 x0 x1 x2 b :=
  lLe_sound (ev2 x0 x1) z2 le2 rfl (le2_ok x0 x1) x2 a b
theorem lt3_ok (x0 x1 x2 : Nat) (a b : P3) : lt3 a b = true → ev3 x0 x1 x2 a < ev3 x0 x1 x2 b :=
  lLt_sound (ev2 x0 x1) z2 le2 lt2 rfl (le2_ok x0 x1) (lt2_ok x0 x1) x2 a b

theorem ev4_add (x0 x1 x2 x3 : Nat) (a b : P4) : ev4 x0 x1 x2 x3 (add4 a b) = ev4 x0 x1 x2 x3 a + ev4 x0 x1 x2 x3 b :=
  lEval_lAdd (ev3 x0 x1 x2) add3 (ev3_add x0 x1 x2) x3 a b
theorem ev4_mul (x0 x1 x2 x3 : Nat) (a b : P4) : ev4 x0 x1 x2 x3 (mul4 a b) = ev4 x0 x1 x2 x3 a * ev4 x0 x1 x2 x3 b :=
  lEval_lMul (ev3 x0 x1 x2) z3 add3 mul3 rfl (ev3_add x0 x1 x2) (ev3_mul x0 x1 x2) x3 a b
theorem le4_ok (x0 x1 x2 x3 : Nat) (a b : P4) : le4 a b = true → ev4 x0 x1 x2 x3 a ≤ ev4 x0 x1 x2 x3 b :=
  lLe_sound (ev3 x0 x1 x2) z3 le3 rfl (le3_ok x0 x1 x2) x3 a b
theorem lt4_ok (x0 x1 x2 x3 : Nat) (a b : P4) : lt4 a b = true → ev4 x0 x1 x2 x3 a < ev4 x0 x1 x2 x3 b :=
  lLt_sound (ev3 x0 x1 x2) z3 le3 lt3 rfl (le3_ok x0 x1 x2) (lt3_ok x0 x1 x2) x3 a b

theorem ev5_add (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    ev5 x0 x1 x2 x3 x4 (add5 a b) = ev5 x0 x1 x2 x3 x4 a + ev5 x0 x1 x2 x3 x4 b :=
  lEval_lAdd (ev4 x0 x1 x2 x3) add4 (ev4_add x0 x1 x2 x3) x4 a b
theorem ev5_mul (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    ev5 x0 x1 x2 x3 x4 (mul5 a b) = ev5 x0 x1 x2 x3 x4 a * ev5 x0 x1 x2 x3 x4 b :=
  lEval_lMul (ev4 x0 x1 x2 x3) z4 add4 mul4 rfl (ev4_add x0 x1 x2 x3) (ev4_mul x0 x1 x2 x3) x4 a b
theorem le5_sound (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    le5 a b = true → ev5 x0 x1 x2 x3 x4 a ≤ ev5 x0 x1 x2 x3 x4 b :=
  lLe_sound (ev4 x0 x1 x2 x3) z4 le4 rfl (le4_ok x0 x1 x2 x3) x4 a b
theorem lt5_sound (x0 x1 x2 x3 x4 : Nat) (a b : P5) :
    lt5 a b = true → ev5 x0 x1 x2 x3 x4 a < ev5 x0 x1 x2 x3 x4 b :=
  lLt_sound (ev4 x0 x1 x2 x3) z4 le4 lt4 rfl (le4_ok x0 x1 x2 x3) (lt4_ok x0 x1 x2 x3) x4 a b

def c5 (n : Nat) : P5 := [[[[[n]]]]]
def v0 : P5 := [[[[[0, 1]]]]]
def v1 : P5 := [[[[[], [1]]]]]
def v2 : P5 := [[[[], [[1]]]]]
def v3 : P5 := [[[], [[[1]]]]]
def v4 : P5 := [[], [[[[1]]]]]
def sc5 (c : Nat) (p : P5) : P5 := mul5 (c5 c) p
def lin5 (a0 a1 a2 a3 a4 k : Nat) : P5 :=
  add5 (sc5 a0 v0) (add5 (sc5 a1 v1) (add5 (sc5 a2 v2) (add5 (sc5 a3 v3) (add5 (sc5 a4 v4) (c5 k)))))

theorem ev5_c5 (x0 x1 x2 x3 x4 n : Nat) : ev5 x0 x1 x2 x3 x4 (c5 n) = n := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, c5]
theorem ev5_v0 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v0 = x0 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v0]
theorem ev5_v1 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v1 = x1 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v1]
theorem ev5_v2 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v2 = x2 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v2]
theorem ev5_v3 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v3 = x3 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v3]
theorem ev5_v4 (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 v4 = x4 := by
  simp [ev5, ev4, ev3, ev2, ev1, lEval, v4]
theorem ev5_sc5 (x0 x1 x2 x3 x4 c : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (sc5 c p) = c * ev5 x0 x1 x2 x3 x4 p := by
  simp [sc5, ev5_mul, ev5_c5]
theorem ev5_lin5 (x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 k : Nat) :
    ev5 x0 x1 x2 x3 x4 (lin5 a0 a1 a2 a3 a4 k) =
    a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 + k := by
  simp only [lin5, ev5_add, ev5_sc5, ev5_v0, ev5_v1, ev5_v2, ev5_v3, ev5_v4, ev5_c5]
  omega

-- Verified combinatorial & Abel A_+ toolkit for Erdos1182RecordV5.lean (Lean 4.36.0, zero imports)

theorem natCast_add_eq (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by grind
theorem natCast_mul_eq (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by grind

theorem nat_two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · let d := b - a; have hb : b = a + d := by omega
    rw [hb]; grind
  · let d := a - b; have ha : a = b + d := by omega
    rw [ha]; grind

def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

theorem sumUpTo_mono (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) :
    ∀ n, sumUpTo f n ≤ sumUpTo g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumUpTo_mono f g h n) (h n)

theorem sumUpTo_mono_len (f : Nat → Nat) : ∀ {a b : Nat}, a ≤ b → sumUpTo f a ≤ sumUpTo f b
  | a, 0, hab => by
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | a, b + 1, hab => by
    by_cases h : a ≤ b
    · exact Nat.le_trans (sumUpTo_mono_len f h) (by rw [sumUpTo]; omega)
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem sumUpTo_split (f : Nat → Nat) (k n : Nat) (hkn : k ≤ n) :
    sumUpTo f n = sumUpTo f k + sumUpTo (fun i => f (k + i)) (n - k) := by
  have h : ∀ m, sumUpTo f (k + m) = sumUpTo f k + sumUpTo (fun i => f (k + i)) m := by
    intro m
    induction m with
    | zero => simp [sumUpTo]
    | succ m ih =>
      rw [show k + (m + 1) = k + m + 1 by omega, sumUpTo, ih, sumUpTo, Nat.add_assoc]
  have h1 := h (n - k)
  rw [show k + (n - k) = n by omega] at h1
  exact h1

theorem sum_half_even_id :
    ∀ q, sumUpTo (fun m => if m < 2 then 0 else m / 2) (2 * q + 1) = q * q
  | 0 => rfl
  | q + 1 => by
    have ih := sum_half_even_id q
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega]
    rw [sumUpTo, sumUpTo, ih]
    have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 2) / 2 = q + 1 := by omega
    by_cases hq0 : q = 0
    · subst hq0; decide
    · simp only [show ¬(2 * q + 1 < 2) by omega, show ¬(2 * q + 2 < 2) by omega, ↓reduceIte]
      rw [h1, h2]; grind

theorem sum_half_floor_sq_le (K : Nat) :
    4 * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1) ≤
      if K ≤ 1 then 0 else K * K := by
  by_cases hK1 : K ≤ 1
  · simp only [hK1, ↓reduceIte]
    have : K = 0 ∨ K = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · simp only [hK1, ↓reduceIte]
    let q := K / 2
    by_cases hodd : K % 2 = 0
    · have hK : K = 2 * q := by dsimp [q]; omega
      rw [hK, sum_half_even_id q]; grind
    · have hK : K = 2 * q + 1 := by dsimp [q]; omega
      rw [hK, show 2 * q + 1 + 1 = (2 * q + 1) + 1 by omega, sumUpTo, sum_half_even_id q]
      simp only [show ¬(2 * q + 1 < 2) by omega, ↓reduceIte]
      have h1 : (2 * q + 1) / 2 = q := by omega
      rw [h1]; grind

theorem prefix_s1_bound_dtpos (D S dt : Nat) (hS : 2 * S < 3 * D) :
    ∀ K, 2 * sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) (K + 1) ≤
      if K ≤ 1 then 0 else (3 * D - 2 * S) * (K * (K + 1) / 2 - 1) + (K - 1) * (D * dt) := by
  intro K
  induction K with
  | zero => simp [sumUpTo]
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [sumUpTo]
    · have hk1 : 1 ≤ k := by omega
      have hterm : 2 * (D * ((3 * (k + 1) + dt) / 2) - S * (k + 1)) ≤
          (3 * D - 2 * S) * (k + 1) + D * dt := by
        have hdiv : 2 * ((3 * (k + 1) + dt) / 2) ≤ 3 * (k + 1) + dt := Nat.mul_div_le _ 2
        have hmul : 2 * (D * ((3 * (k + 1) + dt) / 2)) ≤ 3 * D * (k + 1) + D * dt := by
          calc 2 * (D * ((3 * (k + 1) + dt) / 2)) = D * (2 * ((3 * (k + 1) + dt) / 2)) := by grind
            _ ≤ D * (3 * (k + 1) + dt) := Nat.mul_le_mul_left D hdiv
            _ = 3 * D * (k + 1) + D * dt := by grind
        have h3s : 2 * S * (k + 1) ≤ 3 * D * (k + 1) := Nat.mul_le_mul_right (k + 1) (Nat.le_of_lt hS)
        have hsm : (3 * D - 2 * S) * (k + 1) = 3 * D * (k + 1) - 2 * S * (k + 1) := Nat.sub_mul _ _ _
        have h2s : 2 * (S * (k + 1)) = 2 * S * (k + 1) := by grind
        by_cases hc : S * (k + 1) ≤ D * ((3 * (k + 1) + dt) / 2)
        · have hsub : 2 * (D * ((3 * (k + 1) + dt) / 2) - S * (k + 1)) =
              2 * (D * ((3 * (k + 1) + dt) / 2)) - 2 * (S * (k + 1)) := Nat.mul_sub_left_distrib _ _ _
          omega
        · have hz : D * ((3 * (k + 1) + dt) / 2) - S * (k + 1) = 0 := by omega
          rw [hz, Nat.mul_zero]; exact Nat.zero_le _
      have hk_id : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have h2 : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by grind
        omega
      have hk_ge1 : 1 ≤ k * (k + 1) / 2 := by
        have : 2 ≤ k * (k + 1) := by
          calc 2 = 1 * 2 := rfl
            _ ≤ k * (k + 1) := Nat.mul_le_mul hk1 (by omega)
        omega
      have hk2_not : ¬(k + 1 < 2) := by omega
      have hk2_le : ¬(k + 1 ≤ 1) := by omega
      by_cases hk_eq1 : k = 1
      · subst hk_eq1
        have hs2 : sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) 2 = 0 := by
          simp [sumUpTo]
        rw [sumUpTo, hs2, Nat.zero_add]
        simp only [hk2_not, hk2_le, ↓reduceIte]
        have heq1 : (1 + 1) * (1 + 1 + 1) / 2 - 1 = 2 := rfl
        rw [heq1, show (1 + 1 - 1 : Nat) = 1 by rfl, Nat.one_mul]
        exact hterm
      · have hk2 : 2 ≤ k := by omega
        have hkn : ¬(k ≤ 1) := by omega
        rw [sumUpTo]
        simp only [hk2_not, ↓reduceIte]
        simp only [hkn, ↓reduceIte] at ih
        simp only [hk2_le, ↓reduceIte]
        have hsub : (k + 1) * (k + 2) / 2 - 1 = (k * (k + 1) / 2 - 1) + (k + 1) := by
          rw [hk_id]; omega
        have hkd : k + 1 - 1 = (k - 1) + 1 := by omega
        have hadd := Nat.add_le_add ih hterm
        calc 2 * (sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) (k + 1) +
                (D * ((3 * (k + 1) + dt) / 2) - S * (k + 1)))
            = 2 * sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) (k + 1) +
                2 * (D * ((3 * (k + 1) + dt) / 2) - S * (k + 1)) := Nat.mul_add 2 _ _
          _ ≤ ((3 * D - 2 * S) * (k * (k + 1) / 2 - 1) + (k - 1) * (D * dt)) +
                ((3 * D - 2 * S) * (k + 1) + D * dt) := hadd
          _ = (3 * D - 2 * S) * ((k * (k + 1) / 2 - 1) + (k + 1)) +
                ((k - 1) + 1) * (D * dt) := by grind
          _ = (3 * D - 2 * S) * ((k + 1) * (k + 2) / 2 - 1) + (k + 1 - 1) * (D * dt) := by
              rw [hsub, hkd]

theorem nat_two_mul_adj_div2 (K : Nat) : 2 * (K * (K + 1) / 2) = K * (K + 1) := by
  by_cases hodd : K % 2 = 0
  · obtain ⟨q, hq⟩ : ∃ q, K = 2 * q := ⟨K / 2, by omega⟩
    subst hq
    have hmul : 2 * q * (2 * q + 1) = 2 * (q * (2 * q + 1)) := by grind
    rw [hmul, Nat.mul_div_right _ (by omega)]
  · obtain ⟨q, hq⟩ : ∃ q, K = 2 * q + 1 := ⟨K / 2, by omega⟩
    subst hq
    have hmul : (2 * q + 1) * (2 * q + 1 + 1) = 2 * ((2 * q + 1) * (q + 1)) := by grind
    rw [hmul, Nat.mul_div_right _ (by omega)]

theorem prefix_s1_bound_dt0_leS (D S : Nat) (hS : D ≤ S) (K : Nat) :
    4 * sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1) ≤
      if K ≤ 1 then 0 else (3 * D - 2 * S) * (K * K) := by
  have hterm : ∀ m, (if m < 2 then 0 else D * (3 * m / 2) - S * m) ≤
      (3 * D - 2 * S) * (if m < 2 then 0 else m / 2) := by
    intro m
    by_cases hm : m < 2
    · simp only [hm, ↓reduceIte, Nat.mul_zero, Nat.le_refl]
    · simp only [hm, ↓reduceIte]
      by_cases he : m % 2 = 0
      · obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        subst hq
        have h1 : 3 * (2 * q) / 2 = 3 * q := by omega
        have h2 : 2 * q / 2 = q := by omega
        rw [h1, h2]
        have hsub : D * (3 * q) - S * (2 * q) = (3 * D - 2 * S) * q := by
          rw [Nat.sub_mul]; grind
        rw [hsub]; exact Nat.le_refl _
      · obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
        subst hq
        have h1 : 3 * (2 * q + 1) / 2 = 3 * q + 1 := by omega
        have h2 : (2 * q + 1) / 2 = q := by omega
        rw [h1, h2]
        have hs : D * (3 * q + 1) = 3 * D * q + D := by grind
        have ht : S * (2 * q + 1) = 2 * S * q + S := by grind
        have hu : (3 * D - 2 * S) * q = 3 * D * q - 2 * S * q := Nat.sub_mul _ _ _
        omega
  have hsum : sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1) ≤
      (3 * D - 2 * S) * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1) := by
    have hmul_sum : ∀ f n c, sumUpTo (fun m => c * f m) n = c * sumUpTo f n := by
      intro f n c
      induction n with
      | zero => simp [sumUpTo]
      | succ n ih => simp only [sumUpTo, ih, Nat.mul_add]
    rw [← hmul_sum]
    exact sumUpTo_mono _ _ hterm (K + 1)
  by_cases hK1 : K ≤ 1
  · simp only [hK1, ↓reduceIte]
    have hk : K = 0 ∨ K = 1 := by omega
    rcases hk with rfl | rfl <;> simp [sumUpTo]
  · simp only [hK1, ↓reduceIte]
    have hsq := sum_half_floor_sq_le K
    simp only [hK1, ↓reduceIte] at hsq
    calc 4 * sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1)
        ≤ 4 * ((3 * D - 2 * S) * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1)) := Nat.mul_le_mul_left 4 hsum
      _ = (3 * D - 2 * S) * (4 * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1)) := by grind
      _ ≤ (3 * D - 2 * S) * (K * K) := Nat.mul_le_mul_left _ hsq

theorem prefix_s1_bound_dt0_gtS (D S : Nat) (hS : S ≤ D) (K : Nat) :
    4 * sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1) ≤
      if K ≤ 1 then 0 else D * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2) := by
  have hsplit : ∀ m, (if m < 2 then 0 else D * (3 * m / 2) - S * m) ≤
      (D - S) * (if m < 2 then 0 else m) + D * (if m < 2 then 0 else m / 2) := by
    intro m
    by_cases hm : m < 2
    · simp only [hm, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.le_refl]
    · simp only [hm, ↓reduceIte]
      have hdiv : 3 * m / 2 = m + m / 2 := by omega
      rw [hdiv, Nat.mul_add, Nat.sub_mul]
      have hsm : S * m ≤ D * m := Nat.mul_le_mul_right m hS
      omega
  have hsum_id : ∀ n, 2 * sumUpTo (fun m => if m < 2 then 0 else m) (n + 1) =
      if n ≤ 1 then 0 else n * n + n - 2 := by
    intro n
    induction n with
    | zero => simp [sumUpTo]
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [sumUpTo]
      · by_cases hk1 : k = 1
        · subst hk1; simp [sumUpTo]
        · have hk2 : ¬(k ≤ 1) := by omega
          have hk2s : ¬(k + 1 ≤ 1) := by omega
          have hk2m : ¬(k + 1 < 2) := by omega
          have hk_ge2 : 2 ≤ k := by omega
          have hkk : 4 ≤ k * k := Nat.mul_le_mul hk_ge2 hk_ge2
          have hge2 : 2 ≤ k * k + k := by omega
          rw [sumUpTo]
          simp only [hk2m, ↓reduceIte, hk2, ↓reduceIte] at ih ⊢
          simp only [hk2s, ↓reduceIte]
          rw [Nat.mul_add, ih]; grind
  have hlin_sum : ∀ f g c1 c2 n,
      sumUpTo (fun m => c1 * f m + c2 * g m) n = c1 * sumUpTo f n + c2 * sumUpTo g n := by
    intro f g c1 c2 n
    induction n with
    | zero => simp [sumUpTo]
    | succ n ih => simp only [sumUpTo, ih]; grind
  have hmono := sumUpTo_mono _ _ hsplit (K + 1)
  rw [hlin_sum] at hmono
  by_cases hK1 : K ≤ 1
  · simp only [hK1, ↓reduceIte]
    have hk : K = 0 ∨ K = 1 := by omega
    rcases hk with rfl | rfl <;> simp [sumUpTo]
  · simp only [hK1, ↓reduceIte]
    have hK2 : 2 ≤ K := by omega
    have hKK4 : 4 ≤ K * K := Nat.mul_le_mul hK2 hK2
    have hid := hsum_id K
    simp only [hK1, ↓reduceIte] at hid
    have hsq := sum_half_floor_sq_le K
    simp only [hK1, ↓reduceIte] at hsq
    have h4 : 4 * ((D - S) * sumUpTo (fun m => if m < 2 then 0 else m) (K + 1) +
        D * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1)) =
        2 * (D - S) * (2 * sumUpTo (fun m => if m < 2 then 0 else m) (K + 1)) +
        D * (4 * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1)) := by grind
    have h4le : 4 * sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1) ≤
        2 * (D - S) * (K * K + K - 2) + D * (K * K) := by
      calc 4 * sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1)
          ≤ 4 * ((D - S) * sumUpTo (fun m => if m < 2 then 0 else m) (K + 1) +
            D * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1)) := Nat.mul_le_mul_left 4 hmono
        _ = 2 * (D - S) * (2 * sumUpTo (fun m => if m < 2 then 0 else m) (K + 1)) +
            D * (4 * sumUpTo (fun m => if m < 2 then 0 else m / 2) (K + 1)) := h4
        _ ≤ 2 * (D - S) * (K * K + K - 2) + D * (K * K) := by
            rw [hid]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left D hsq) _
    have hsub1 : 2 * (D - S) * (K * K + K - 2) =
        2 * D * (K * K + K - 2) - 2 * S * (K * K + K - 2) := by
      rw [show 2 * (D - S) = 2 * D - 2 * S by omega, Nat.sub_mul]
    have hsub2 : 2 * D * (K * K + K - 2) + D * (K * K) = D * (3 * K * K + 2 * K - 4) := by
      have hk_id : 2 * (K * K + K - 2) + K * K = 3 * K * K + 2 * K - 4 := by
        have hkk_eq : 3 * K * K + 2 * K = 2 * (K * K + K) + K * K := by grind
        rw [hkk_eq]
        omega
      rw [← hk_id, Nat.mul_add]; grind
    have hle_sub : 2 * S * (K * K + K - 2) ≤ 2 * D * (K * K + K - 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hS)
    omega

theorem tail_s2_bound (r S n : Nat) (hS_pos : 0 < S) :
    8 * S * sumUpTo (fun j => r - S * (j + 1)) n ≤
      if r < S then 0 else (2 * r - S) * (2 * r - S) := by
  by_cases hr : r < S
  · simp only [hr, ↓reduceIte]
    have hz : ∀ j, r - S * (j + 1) = 0 := by
      intro j
      have : S ≤ S * (j + 1) := Nat.le_mul_of_pos_right S (by omega)
      omega
    have hzero : ∀ m, sumUpTo (fun j => r - S * (j + 1)) m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [sumUpTo, ih, hz m]
    rw [hzero n, Nat.mul_zero]; exact Nat.zero_le _
  · simp only [hr, ↓reduceIte]
    have hident : ∀ k, S * k ≤ r →
        (8 * (S : Int) * sumUpTo (fun j => r - S * (j + 1)) k : Int) +
          (2 * (r : Int) - (2 * k + 1) * S) * (2 * r - (2 * k + 1) * S) =
        (2 * (r : Int) - S) * (2 * r - S) := by
      intro k hk
      induction k with
      | zero => simp [sumUpTo]
      | succ k ih =>
        have hk0 : S * k ≤ r := by
          have : S * k ≤ S * (k + 1) := Nat.mul_le_mul_left S (by omega)
          omega
        have ih0 := ih hk0
        rw [sumUpTo]
        have hmul_sk : S * (k + 1) ≤ r := hk
        have hsk_cast : ((S * (k + 1) : Nat) : Int) = (S : Int) * (k + 1) := by grind
        have hstep : ((r - S * (k + 1) : Nat) : Int) = (r : Int) - S * (k + 1) := by
          rw [Int.ofNat_sub hmul_sk, hsk_cast]
        have hsum_cast : ((sumUpTo (fun j => r - S * (j + 1)) k + (r - S * (k + 1)) : Nat) : Int) =
            (sumUpTo (fun j => r - S * (j + 1)) k : Int) + ((r : Int) - S * (k + 1)) := by
          rw [natCast_add_eq, hstep]
        grind
    have hle_k : ∀ k, S * k ≤ r →
        8 * S * sumUpTo (fun j => r - S * (j + 1)) k ≤ (2 * r - S) * (2 * r - S) := by
      intro k hk
      have hid := hident k hk
      have hsq0 : (0 : Int) ≤ (2 * (r : Int) - (2 * k + 1) * S) * (2 * r - (2 * k + 1) * S) :=
        int_sq_nonneg _
      have h2r : S ≤ 2 * r := by omega
      have hcast : ((2 * r - S : Nat) : Int) = 2 * (r : Int) - S := by
        rw [Int.ofNat_sub h2r]; grind
      have hlhs : ((8 * S * sumUpTo (fun j => r - S * (j + 1)) k : Nat) : Int) =
          8 * (S : Int) * sumUpTo (fun j => r - S * (j + 1)) k := by grind
      have hrhs : (((2 * r - S) * (2 * r - S) : Nat) : Int) =
          (2 * (r : Int) - S) * (2 * r - S) := by
        rw [natCast_mul_eq, hcast]
      exact Int.ofNat_le.mp (by rw [hlhs, hrhs]; omega)
    by_cases hsn : S * n ≤ r
    · exact hle_k n hsn
    · let q := r / S
      have hqn : q < n := by
        by_cases hnq : n ≤ q
        · have hsq : S * q ≤ r := Nat.mul_div_le r S
          have : S * n ≤ S * q := Nat.mul_le_mul_left S hnq
          exact False.elim (hsn (Nat.le_trans this hsq))
        · omega
      have hsq : S * q ≤ r := Nat.mul_div_le r S
      have hqr : r < S * (q + 1) := by
        have hm := Nat.div_add_mod r S
        have hmod := Nat.mod_lt r hS_pos
        dsimp [q]; grind
      have hconst : ∀ m, q ≤ m → sumUpTo (fun j => r - S * (j + 1)) m =
          sumUpTo (fun j => r - S * (j + 1)) q := by
        intro m hm
        induction m with
        | zero =>
          have hq0 : q = 0 := Nat.eq_zero_of_le_zero hm
          rw [hq0]
        | succ m ih =>
          by_cases hqm : q ≤ m
          · rw [sumUpTo, ih hqm]
            have hz : r - S * (m + 1) = 0 := by
              have : S * (q + 1) ≤ S * (m + 1) := Nat.mul_le_mul_left S (by omega)
              omega
            rw [hz, Nat.add_zero]
          · have hm1 : m + 1 = q := by omega
            rw [hm1]
      rw [hconst n (Nat.le_of_lt hqn)]
      exact hle_k q hsq

theorem abel_lowS_alg_dt0_leS_12 (D S alpha K rem : Nat)
    (hS : 2 * S < 3 * D) (hK2 : 2 ≤ K) (hrem : rem ≤ 2) (hdiv : 2 * alpha = 3 * K + rem) :
    let r := D * alpha - S * K
    12 * S * (3 * D - 2 * S) * (K * K) +
      (if S * (K + 1) ≤ D * alpha then 6 * (2 * r - S) * (2 * r - S) else 0) ≤
      4 * ((6 * D * D - 4 * D * S) * alpha * alpha) := by
  intro r
  have hS_z : (0 : Int) ≤ S := by omega
  have h2S3D : 2 * S ≤ 3 * D := Nat.le_of_lt hS
  have hcast3DS : ((3 * D - 2 * S : Nat) : Int) = 3 * (D : Int) - 2 * S := by
    rw [Int.ofNat_sub h2S3D]; grind
  have h46 : 4 * D * S ≤ 6 * D * D := by
    calc 4 * D * S = 2 * D * (2 * S) := by grind
      _ ≤ 2 * D * (3 * D) := Nat.mul_le_mul_left (2 * D) h2S3D
      _ = 6 * D * D := by grind
  have hcast64 : ((6 * D * D - 4 * D * S : Nat) : Int) = 6 * (D : Int) * D - 4 * D * S := by
    rw [Int.ofNat_sub h46]; grind
  have hdiv_z : (2 : Int) * alpha = 3 * K + rem := by omega
  have h12_cast : ((12 * S * (3 * D - 2 * S) * (K * K) : Nat) : Int) =
      12 * (S : Int) * (3 * D - 2 * S) * (K * K) := by
    simp only [natCast_mul_eq, hcast3DS]; grind
  have hrhs_cast : ((4 * ((6 * D * D - 4 * D * S) * alpha * alpha) : Nat) : Int) =
      4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) := by
    simp only [natCast_mul_eq, hcast64]; grind
  by_cases hSr : S * (K + 1) ≤ D * alpha
  · simp only [hSr, ↓reduceIte]
    have h2Sr : 2 * S * (K + 1) ≤ D * (3 * K + rem) := by
      have hmul := Nat.mul_le_mul_left 2 hSr
      rw [show 2 * (D * alpha) = D * (2 * alpha) by grind, hdiv] at hmul
      grind
    let w : Int := (D : Int) * (3 * K + rem) - 2 * S * (K + 1)
    have hw_nn : 0 ≤ w := by
      dsimp [w]
      have hcast_lhs : ((2 * S * (K + 1) : Nat) : Int) = 2 * (S : Int) * (K + 1) := by grind
      have hcast_rhs : ((D * (3 * K + rem) : Nat) : Int) = (D : Int) * (3 * K + rem) := by grind
      have := Int.ofNat_le.mpr h2Sr
      rw [hcast_lhs, hcast_rhs] at this; omega
    let cD : Int := 2 * (9 * K - rem * rem + 3 * rem)
    let cS : Int := 3 * (4 * K + 1)
    have hrem2 : (0 : Int) ≤ 3 * (rem : Int) - rem * rem := by
      have : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hcD_nn : 0 ≤ cD := by dsimp [cD]; omega
    have h2gap : (0 : Int) ≤ 2 * ((K : Int) + 1) * cD - (3 * K + rem) * cS := by
      have hk0 : (2 : Int) ≤ K := by omega
      have : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
      rcases this with rfl | rfl | rfl <;> (dsimp [cD, cS]; grind)
    have h2gap' : (0 : Int) ≤ (3 * (K : Int) + rem) * ((D : Int) * cD - S * cS) := by
      have hid1 : (3 * (K : Int) + rem) * ((D : Int) * cD - S * cS) =
          w * cD + S * (2 * (K + 1) * cD - (3 * K + rem) * cS) := by
        dsimp [w]; grind
      rw [hid1]
      exact Int.add_nonneg (Int.mul_nonneg hw_nn hcD_nn) (Int.mul_nonneg hS_z h2gap)
    have hDcS : (0 : Int) ≤ (D : Int) * cD - S * cS := by
      by_cases hpos : (0 : Int) ≤ (D : Int) * cD - S * cS
      · exact hpos
      · have hneg : (D : Int) * cD - S * cS ≤ -1 := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ 3 * K + rem)
        exact False.elim (by omega)
    have h2S : (0 : Int) ≤ 2 * (S : Int) * ((D : Int) * cD - S * cS) :=
      Int.mul_nonneg (by omega) hDcS
    have hid2 : 4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) -
        (12 * S * (3 * D - 2 * S) * (K * K) +
          6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S)) =
        2 * S * (D * cD - S * cS) := by
      dsimp [cD, cS]; grind
    have hSK : S * K ≤ D * alpha := by
      have h1 : 2 * (S * K) < 3 * (D * K) := by
        have := Nat.mul_lt_mul_of_pos_right hS (by omega : 0 < K); grind
      have h2 : 3 * (D * K) ≤ 2 * (D * alpha) := by
        have := Nat.mul_le_mul_left D (by omega : 3 * K ≤ 2 * alpha); grind
      omega
    have hcastr : ((r : Nat) : Int) = (D : Int) * alpha - S * K := by
      dsimp [r]; rw [Int.ofNat_sub hSK]; grind
    have hsq_le : ((6 * (2 * r - S) * (2 * r - S) : Nat) : Int) ≤
        6 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) := by
      by_cases h2r : S ≤ 2 * r
      · have h2r_c : ((2 * r - S : Nat) : Int) = 2 * ((D : Int) * alpha - S * K) - S := by
          rw [Int.ofNat_sub h2r, natCast_mul_eq, hcastr]; grind
        have : ((6 * (2 * r - S) * (2 * r - S) : Nat) : Int) =
            6 * ((2 * r - S : Nat) : Int) * ((2 * r - S : Nat) : Int) := by grind
        rw [this, h2r_c]; exact Int.le_refl _
      · have hz : 2 * r - S = 0 := by omega
        simp only [hz, Nat.mul_zero]
        rw [Int.mul_assoc]
        exact Int.mul_nonneg (by decide) (int_sq_nonneg _)
    have hdiff_nn : (0 : Int) ≤ ((4 * ((6 * D * D - 4 * D * S) * alpha * alpha) : Nat) : Int) -
        ((12 * S * (3 * D - 2 * S) * (K * K) + 6 * (2 * r - S) * (2 * r - S) : Nat) : Int) := by
      rw [hrhs_cast, natCast_add_eq, h12_cast]
      omega
    exact Int.ofNat_le.mp (Int.sub_nonneg.mp hdiff_nn)
  · simp only [hSr, ↓reduceIte, Nat.add_zero]
    have h_nr : (0 : Int) ≤ 9 * (4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) -
        12 * S * (3 * D - 2 * S) * (K * K)) := by
      let z : Int := 3 * D - 2 * S
      have hz_nn : 0 ≤ z := by omega
      have h1 : (0 : Int) ≤ 12 * (rem : Int) * (6 * K + rem) * S * z := by
        have hkr : (0 : Int) ≤ (rem : Int) * (6 * K + rem) := Int.mul_nonneg (by omega) (by omega)
        have hrem_6 : (0 : Int) ≤ 12 * ((rem : Int) * (6 * K + rem)) := Int.mul_nonneg (by omega) hkr
        have hS1 : (0 : Int) ≤ 12 * ((rem : Int) * (6 * K + rem)) * S := Int.mul_nonneg hrem_6 (by omega)
        have hz1 : (0 : Int) ≤ 12 * ((rem : Int) * (6 * K + rem)) * S * z := Int.mul_nonneg hS1 hz_nn
        grind
      have h2 : (0 : Int) ≤ 6 * (3 * (K : Int) + rem) * (3 * K + rem) * z * z := by
        have hsq : (0 : Int) ≤ (3 * (K : Int) + rem) * (3 * (K : Int) + rem) := int_sq_nonneg _
        have h6 : (0 : Int) ≤ 6 * ((3 * (K : Int) + rem) * (3 * K + rem)) := Int.mul_nonneg (by omega) hsq
        have hzz : (0 : Int) ≤ z * z := int_sq_nonneg z
        have hmul := Int.mul_nonneg h6 hzz
        grind
      have hid : 9 * (4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) -
          12 * S * (3 * D - 2 * S) * (K * K)) =
          12 * rem * (6 * K + rem) * S * z +
            6 * (3 * K + rem) * (3 * K + rem) * z * z := by
        dsimp [z]; grind
      rw [hid]; exact Int.add_nonneg h1 h2
    have h_nr0 : (0 : Int) ≤ 4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) -
        12 * S * (3 * D - 2 * S) * (K * K) := by
      by_cases hp : (0 : Int) ≤ 4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) -
          12 * S * (3 * D - 2 * S) * (K * K)
      · exact hp
      · have hn : 4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) -
            12 * S * (3 * D - 2 * S) * (K * K) ≤ -1 := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hn (by decide : (0 : Int) ≤ 9)
        exact False.elim (by omega)
    have hdiff_nn : (0 : Int) ≤ ((4 * ((6 * D * D - 4 * D * S) * alpha * alpha) : Nat) : Int) -
        ((12 * S * (3 * D - 2 * S) * (K * K) : Nat) : Int) := by
      rw [hrhs_cast, h12_cast]; exact h_nr0
    exact Int.ofNat_le.mp (Int.sub_nonneg.mp hdiff_nn)

theorem abel_lowS_alg_dtpos_12 (D S alpha dt K rem : Nat)
    (hS_pos : 0 < S) (hS : 2 * S < 3 * D) (hdt : 1 ≤ dt) (hK2 : 2 ≤ K)
    (hrem : rem ≤ 2) (hdiv : 2 * alpha = 3 * K + dt + rem) :
    let T := K * (K + 1) / 2 - 1
    let r := D * alpha - S * K
    12 * S * ((3 * D - 2 * S) * T + (K - 1) * (D * dt)) +
      (if S * (K + 1) ≤ D * alpha then 3 * (2 * r - S) * (2 * r - S) else 0) ≤
      2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
  intro T r
  have h2T_base : 2 * (K * (K + 1) / 2) = K * (K + 1) := nat_two_mul_adj_div2 K
  have hk_ge2 : 1 ≤ K * (K + 1) / 2 := by
    have : 6 ≤ K * (K + 1) := Nat.mul_le_mul hK2 (show 3 ≤ K + 1 by omega)
    omega
  have hT_bd : 2 * T = K * K + K - 2 := by
    have hk_eq : K * (K + 1) = K * K + K := by grind
    omega
  have h2S3D : 2 * S ≤ 3 * D := Nat.le_of_lt hS
  have h46 : 4 * D * S ≤ 6 * D * D := by
    calc 4 * D * S = 2 * D * (2 * S) := by grind
      _ ≤ 2 * D * (3 * D) := Nat.mul_le_mul_left (2 * D) h2S3D
      _ = 6 * D * D := by grind
  have hcast64 : ((6 * D * D - 4 * D * S : Nat) : Int) = 6 * (D : Int) * D - 4 * D * S := by
    rw [Int.ofNat_sub h46]; grind
  have hdiv_z : (2 : Int) * alpha = 3 * K + dt + rem := by omega
  have h_key : 12 * (S : Int) * ((3 * (D : Int) - 2 * S) * ((K : Int) * K + K - 2)) +
      24 * (S : Int) * (K - 1) * D * dt +
      6 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) ≤
      4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
    let fac : Int := ((dt : Int) - rem + 6) * (dt + rem + 3)
    have hrem_nn : (0 : Int) ≤ rem * (3 - rem) := by
      have : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hfac_nn : (0 : Int) ≤ fac := by
      dsimp [fac]
      exact Int.mul_nonneg (by omega) (by omega)
    have hgap : (0 : Int) ≤ 4 * fac - 81 := by
      have hdt_z : (1 : Int) ≤ dt := by omega
      have hdt2 : (1 : Int) ≤ (dt : Int) * dt := Int.mul_le_mul hdt_z hdt_z (by omega) (by omega)
      have hid_fac : 4 * fac - 81 = 4 * ((dt : Int) * dt) + 36 * dt + 4 * ((rem : Int) * (3 - rem)) - 9 := by
        dsimp [fac]; grind
      rw [hid_fac]
      omega
    have hlin : (0 : Int) ≤ 2 * (D : Int) * fac - 27 * S := by
      have hid1 : 3 * (2 * (D : Int) * fac - 27 * S) =
          (3 * (D : Int) - 2 * S) * (2 * fac) + S * (4 * fac - 81) := by grind
      have hpos : (0 : Int) ≤ (3 * (D : Int) - 2 * S) * (2 * fac) + S * (4 * fac - 81) :=
        Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) hgap)
      omega
    have hid2 : 4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) -
        (12 * (S : Int) * ((3 * (D : Int) - 2 * S) * (K * K + K - 2)) + 24 * S * (K - 1) * D * dt +
          6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S)) =
        2 * S * (2 * D * fac - 27 * S) := by
      dsimp [fac]; grind
    have h2S : (0 : Int) ≤ 2 * (S : Int) * (2 * D * fac - 27 * S) :=
      Int.mul_nonneg (by omega) hlin
    omega
  have hKK4 : 4 ≤ K * K := Nat.mul_le_mul hK2 hK2
  have hcastT : ((2 * T : Nat) : Int) = (K : Int) * K + K - 2 := by
    have hge2 : 2 ≤ K * K + K := by omega
    rw [hT_bd, Int.ofNat_sub hge2]; grind
  have hSK : S * K ≤ D * alpha := by
    have h1 : 2 * (S * K) < 3 * (D * K) := by
      have := Nat.mul_lt_mul_of_pos_right hS (by omega : 0 < K); grind
    have h2 : 3 * (D * K) ≤ 2 * (D * alpha) := by
      have := Nat.mul_le_mul_left D (by omega : 3 * K ≤ 2 * alpha); grind
    omega
  have hlhs_r : ((3 * (2 * r - S) * (2 * r - S) : Nat) : Int) ≤
      3 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) := by
    have hcastr : ((r : Nat) : Int) = (D : Int) * alpha - S * K := by
      dsimp [r]; rw [Int.ofNat_sub hSK]; grind
    by_cases h2r : S ≤ 2 * r
    · have h2r_c : ((2 * r - S : Nat) : Int) = 2 * ((D : Int) * alpha - S * K) - S := by
        rw [Int.ofNat_sub h2r, natCast_mul_eq, hcastr]; grind
      have : ((3 * (2 * r - S) * (2 * r - S) : Nat) : Int) =
          3 * ((2 * r - S : Nat) : Int) * ((2 * r - S : Nat) : Int) := by grind
      rw [this, h2r_c]; exact Int.le_refl _
    · have hz : 2 * r - S = 0 := by omega
      simp only [hz, Nat.mul_zero]
      rw [Int.mul_assoc]
      exact Int.mul_nonneg (by decide) (int_sq_nonneg _)
  have h_ite : ((if S * (K + 1) ≤ D * alpha then 3 * (2 * r - S) * (2 * r - S) else 0 : Nat) : Int) ≤
      3 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) := by
    by_cases hSr : S * (K + 1) ≤ D * alpha
    · simp only [hSr, ↓reduceIte]; exact hlhs_r
    · simp only [hSr, ↓reduceIte]; rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (int_sq_nonneg _)
  have hcast3DS : ((3 * D - 2 * S : Nat) : Int) = 3 * (D : Int) - 2 * S := by
    rw [Int.ofNat_sub h2S3D]; grind
  have hcastK1 : ((K - 1 : Nat) : Int) = (K : Int) - 1 := by
    rw [Int.ofNat_sub (by omega : 1 ≤ K)]; grind
  have hmul_eq : ((2 * (12 * S * ((3 * D - 2 * S) * T + (K - 1) * (D * dt))) : Nat) : Int) =
      12 * (S : Int) * ((3 * (D : Int) - 2 * S) * ((K : Int) * K + K - 2)) +
        24 * (S : Int) * (K - 1) * D * dt := by
    have h1 : 2 * (12 * S * ((3 * D - 2 * S) * T + (K - 1) * (D * dt))) =
        12 * S * ((3 * D - 2 * S) * (2 * T)) + 24 * S * (K - 1) * D * dt := by grind
    rw [h1]
    simp only [natCast_add_eq, natCast_mul_eq, hcast3DS, hcastT, hcastK1]
    grind
  have h2_ite := Int.mul_le_mul_of_nonneg_left h_ite (by decide : (0 : Int) ≤ 2)
  have h6_eq : 2 * (3 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S)) =
      6 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) := by grind
  have hdiff_nn : (0 : Int) ≤ ((2 * (2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt)) : Nat) : Int) -
      ((2 * (12 * S * ((3 * D - 2 * S) * T + (K - 1) * (D * dt)) +
        (if S * (K + 1) ≤ D * alpha then 3 * (2 * r - S) * (2 * r - S) else 0)) : Nat) : Int) := by
    have hrhs_c : ((2 * (2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt)) : Nat) : Int) =
        4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
      simp only [natCast_mul_eq, natCast_add_eq, hcast64]; grind
    have hlhs_c : ((2 * (12 * S * ((3 * D - 2 * S) * T + (K - 1) * (D * dt)) +
        (if S * (K + 1) ≤ D * alpha then 3 * (2 * r - S) * (2 * r - S) else 0)) : Nat) : Int) =
        ((2 * (12 * S * ((3 * D - 2 * S) * T + (K - 1) * (D * dt))) : Nat) : Int) +
        2 * ((if S * (K + 1) ≤ D * alpha then 3 * (2 * r - S) * (2 * r - S) else 0 : Nat) : Int) := by
      simp only [natCast_mul_eq, natCast_add_eq]; grind
    rw [hrhs_c, hlhs_c, hmul_eq]
    omega
  exact Nat.le_of_mul_le_mul_left (Int.ofNat_le.mp (Int.sub_nonneg.mp hdiff_nn)) (by decide : 0 < 2)

theorem abel_lowS_alg_dt0_gtS_12 (D S alpha K rem : Nat)
    (hS_pos : 0 < S) (hSD : S ≤ D) (hK2 : 2 ≤ K) (hrem : rem ≤ 2) (hdiv : 2 * alpha = 3 * K + rem) :
    let r := D * alpha - S * K
    12 * S * (D * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) +
      (if S * (K + 1) ≤ D * alpha then 6 * (2 * r - S) * (2 * r - S) else 0) ≤
      4 * ((6 * D * D - 4 * D * S) * alpha * alpha) := by
  intro r
  have hKK4 : 4 ≤ K * K := Nat.mul_le_mul hK2 hK2
  have h4le : 4 ≤ 3 * K * K + 2 * K := by
    have : 3 * K * K + 2 * K = 3 * (K * K) + 2 * K := by grind
    omega
  have h2le : 2 ≤ K * K + K := by omega
  have h_s1_ge : 2 * S * (K * K + K - 2) ≤ D * (3 * K * K + 2 * K - 4) := by
    have h1 : 2 * (K * K + K - 2) ≤ 3 * K * K + 2 * K - 4 := by
      have hkk_eq : 3 * K * K + 2 * K = 2 * (K * K + K) + K * K := by grind
      rw [hkk_eq]; omega
    calc 2 * S * (K * K + K - 2) = S * (2 * (K * K + K - 2)) := by grind
      _ ≤ D * (2 * (K * K + K - 2)) := Nat.mul_le_mul_right _ hSD
      _ ≤ D * (3 * K * K + 2 * K - 4) := Nat.mul_le_mul_left _ h1
  have h46 : 4 * D * S ≤ 6 * D * D := by
    have h2S3D : 2 * S ≤ 3 * D := by omega
    calc 4 * D * S = 2 * D * (2 * S) := by grind
      _ ≤ 2 * D * (3 * D) := Nat.mul_le_mul_left (2 * D) h2S3D
      _ = 6 * D * D := by grind
  have hcast64 : ((6 * D * D - 4 * D * S : Nat) : Int) = 6 * (D : Int) * D - 4 * D * S := by
    rw [Int.ofNat_sub h46]; grind
  have hdiv_z : (2 : Int) * alpha = 3 * K + rem := by omega
  have hrem_nn : (0 : Int) ≤ rem * (3 - rem) := by
    have : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h_key : 12 * (S : Int) * ((D : Int) * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) +
      6 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) ≤
      4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) := by
    have hlin : (0 : Int) ≤ 4 * (D : Int) * (3 * K + rem * (3 - rem) + 12) - 54 * S := by
      have hSD_z : (S : Int) ≤ D := by omega
      have hK_z : (2 : Int) ≤ K := by omega
      have hfac : (14 : Int) ≤ 3 * K + rem * (3 - rem) + 12 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hfac (by omega : (0 : Int) ≤ 4 * D)
      omega
    have h2S : (0 : Int) ≤ (S : Int) * (4 * D * (3 * K + rem * (3 - rem) + 12) - 54 * S) :=
      Int.mul_nonneg (by omega) hlin
    have hid : 4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) -
        (12 * (S : Int) * ((D : Int) * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) +
          6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S)) =
        S * (4 * D * (3 * K + rem * (3 - rem) + 12) - 54 * S) := by
      grind
    omega
  have hSK : S * K ≤ D * alpha := by
    have h1 : 2 * (S * K) ≤ 2 * (D * K) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right K hSD)
    have h2 : 2 * (D * K) ≤ 2 * (D * alpha) := by
      have : K ≤ alpha := by omega
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D this)
    omega
  have h_ite : ((if S * (K + 1) ≤ D * alpha then 6 * (2 * r - S) * (2 * r - S) else 0 : Nat) : Int) ≤
      6 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) := by
    by_cases hSr : S * (K + 1) ≤ D * alpha
    · simp only [hSr, ↓reduceIte]
      have hcastr : ((r : Nat) : Int) = (D : Int) * alpha - S * K := by
        dsimp [r]; rw [Int.ofNat_sub hSK]; grind
      by_cases h2r : S ≤ 2 * r
      · have h2r_c : ((2 * r - S : Nat) : Int) = 2 * ((D : Int) * alpha - S * K) - S := by
          rw [Int.ofNat_sub h2r, natCast_mul_eq, hcastr]; grind
        have : ((6 * (2 * r - S) * (2 * r - S) : Nat) : Int) =
            6 * ((2 * r - S : Nat) : Int) * ((2 * r - S : Nat) : Int) := by grind
        rw [this, h2r_c]; exact Int.le_refl _
      · have hz : 2 * r - S = 0 := by omega
        simp only [hz, Nat.mul_zero]
        rw [Int.mul_assoc]
        exact Int.mul_nonneg (by decide) (int_sq_nonneg _)
    · simp only [hSr, ↓reduceIte]; rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (int_sq_nonneg _)
  have hcastA : ((3 * K * K + 2 * K - 4 : Nat) : Int) = 3 * (K : Int) * K + 2 * K - 4 := by
    rw [Int.ofNat_sub h4le]; grind
  have hcastB : ((K * K + K - 2 : Nat) : Int) = (K : Int) * K + K - 2 := by
    rw [Int.ofNat_sub h2le]; grind
  have hs1_cast : ((12 * S * (D * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) : Nat) : Int) =
      12 * (S : Int) * ((D : Int) * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) := by
    rw [natCast_mul_eq, natCast_mul_eq, Int.ofNat_sub h_s1_ge]
    simp only [natCast_mul_eq, hcastA, hcastB]; grind
  have hrhs_cast : ((4 * ((6 * D * D - 4 * D * S) * alpha * alpha) : Nat) : Int) =
      4 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha) := by
    simp only [natCast_mul_eq, hcast64]; grind
  have hdiff_nn : (0 : Int) ≤ ((4 * ((6 * D * D - 4 * D * S) * alpha * alpha) : Nat) : Int) -
      ((12 * S * (D * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) +
        (if S * (K + 1) ≤ D * alpha then 6 * (2 * r - S) * (2 * r - S) else 0) : Nat) : Int) := by
    rw [hrhs_cast, natCast_add_eq, hs1_cast]
    omega
  exact Int.ofNat_le.mp (Int.sub_nonneg.mp hdiff_nn)

theorem abel_lowS_alg_Kle1_12 (D S alpha dt K rem : Nat)
    (hS_pos : 0 < S) (hS : 2 * S < 3 * D) (hK1 : K ≤ 1)
    (hrem : rem ≤ 2) (hdiv : 2 * alpha = 3 * K + dt + rem) :
    let r := D * alpha - S * K
    (if S * (K + 1) ≤ D * alpha then 3 * (2 * r - S) * (2 * r - S) else 0) ≤
      2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
  intro r
  have h2S3D : 2 * S ≤ 3 * D := Nat.le_of_lt hS
  have h46 : 4 * D * S ≤ 6 * D * D := by
    calc 4 * D * S = 2 * D * (2 * S) := by grind
      _ ≤ 2 * D * (3 * D) := Nat.mul_le_mul_left (2 * D) h2S3D
      _ = 6 * D * D := by grind
  have hcast64 : ((6 * D * D - 4 * D * S : Nat) : Int) = 6 * (D : Int) * D - 4 * D * S := by
    rw [Int.ofNat_sub h46]; grind
  by_cases hSr : S * (K + 1) ≤ D * alpha
  · simp only [hSr, ↓reduceIte]
    have hDa_pos : 0 < D * alpha := by
      have : 0 < S * (K + 1) := Nat.mul_pos hS_pos (by omega)
      omega
    have ha_pos : 1 ≤ alpha := by
      by_cases ha0 : alpha = 0
      · subst ha0; rw [Nat.mul_zero] at hDa_pos; exact False.elim (by omega)
      · omega
    have hSK : S * K ≤ D * alpha := by
      have : S * K ≤ S * (K + 1) := Nat.mul_le_mul_left S (by omega)
      omega
    have hr_eq : ((r : Nat) : Int) = (D : Int) * alpha - S * K := by
      dsimp [r]; rw [Int.ofNat_sub hSK]; grind
    have hsq_le : ((3 * (2 * r - S) * (2 * r - S) : Nat) : Int) ≤
        3 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) := by
      by_cases h2r : S ≤ 2 * r
      · have h2r_c : ((2 * r - S : Nat) : Int) = 2 * ((D : Int) * alpha - S * K) - S := by
          rw [Int.ofNat_sub h2r, natCast_mul_eq, hr_eq]; grind
        have : ((3 * (2 * r - S) * (2 * r - S) : Nat) : Int) =
            3 * ((2 * r - S : Nat) : Int) * ((2 * r - S : Nat) : Int) := by grind
        rw [this, h2r_c]; exact Int.le_refl _
      · have hz : 2 * r - S = 0 := by omega
        simp only [hz, Nat.mul_zero]
        rw [Int.mul_assoc]
        exact Int.mul_nonneg (by decide) (int_sq_nonneg _)
    have hK_or : K = 0 ∨ K = 1 := by omega
    have h_diff : (0 : Int) ≤ 2 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) -
        3 * (2 * ((D : Int) * alpha - S * K) - S) * (2 * ((D : Int) * alpha - S * K) - S) := by
      rcases hK_or with rfl | rfl
      · have hdt_eq : (dt : Int) = 2 * alpha - rem := by omega
        have hDa_S : (S : Int) ≤ D * alpha := by
          have : S * (0 + 1) ≤ D * alpha := hSr
          rw [Nat.mul_one] at this; exact Int.ofNat_le.mpr this
        have hpos_da : (1 : Int) ≤ 2 * (alpha : Int) - 2 * rem + 3 := by omega
        have hid : 2 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) -
            3 * (2 * ((D : Int) * alpha - S * ↑(0 : Nat)) - S) * (2 * ((D : Int) * alpha - S * ↑(0 : Nat)) - S) =
            S * (4 * (D * alpha) * (2 * alpha - 2 * rem + 3) - 3 * S) := by grind
        rw [hid]
        have h4 : 4 * (S : Int) ≤ 4 * (D * alpha) * (2 * alpha - 2 * rem + 3) := by
          calc 4 * (S : Int) = 4 * S * 1 := by grind
            _ ≤ 4 * (D * alpha) * (2 * alpha - 2 * rem + 3) := by
                have h1 : 4 * (S : Int) ≤ 4 * (D * alpha) := by omega
                exact Int.mul_le_mul h1 hpos_da (by omega) (by omega)
        exact Int.mul_nonneg (by omega) (by omega)
      · have hdt_eq : (dt : Int) = 2 * alpha - 3 - rem := by omega
        have h2S_Da : 2 * (S : Int) ≤ D * alpha := by
          have : S * (1 + 1) ≤ D * alpha := hSr
          have : 2 * S ≤ D * alpha := by grind
          exact Int.ofNat_le.mpr this
        have ha2 : 4 ≤ 2 * alpha := by omega
        have hpos_da : (4 : Int) ≤ 2 * (alpha : Int) - 2 * rem + 3 := by omega
        have hid : 2 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) -
            3 * (2 * ((D : Int) * alpha - S * ↑(1 : Nat)) - S) * (2 * ((D : Int) * alpha - S * ↑(1 : Nat)) - S) =
            S * (4 * (D * alpha) * (2 * alpha - 2 * rem + 3) - 27 * S) := by grind
        rw [hid]
        have h32 : 32 * (S : Int) ≤ 4 * (D * alpha) * (2 * alpha - 2 * rem + 3) := by
          calc 32 * (S : Int) = (8 * S) * 4 := by grind
            _ ≤ (4 * (D * alpha)) * (2 * alpha - 2 * rem + 3) := by
                have h1 : 8 * (S : Int) ≤ 4 * (D * alpha) := by omega
                exact Int.mul_le_mul h1 hpos_da (by omega) (by omega)
        exact Int.mul_nonneg (by omega) (by omega)
    have hrhs_cast : ((2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) : Nat) : Int) =
        2 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
      simp only [natCast_mul_eq, natCast_add_eq, hcast64]; grind
    exact Int.ofNat_le.mp (Int.sub_nonneg.mp (by rw [hrhs_cast]; omega))
  · simp only [hSr, ↓reduceIte]; exact Nat.zero_le _

theorem abel_lowS_nat (D S dt alpha N : Nat) (hS_pos : 0 < S) (hS : 2 * S < 3 * D) :
    12 * S * sumUpTo (fun m => if m < 2 then 0 else min (D * ((3 * m + dt) / 2)) (D * alpha) - S * m) N ≤
      (6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt := by
  let f := fun m => if m < 2 then 0 else min (D * ((3 * m + dt) / 2)) (D * alpha) - S * m
  by_cases hdt_a : 2 * alpha < dt
  · by_cases hN0 : N = 0
    · rw [hN0]; simp [sumUpTo]
    · have hN1 : 1 ≤ N := by omega
      have hsplit1 : sumUpTo f N = f 0 + sumUpTo (fun i => f (1 + i)) (N - 1) := by
        have h := sumUpTo_split f 1 N hN1
        rw [show sumUpTo f 1 = 0 + f 0 by rfl, Nat.zero_add] at h
        exact h
      have hf0 : f 0 = 0 := rfl
      have hf_shift : ∀ i, f (1 + i) ≤ D * alpha - S * (i + 1) := by
        intro i
        dsimp [f]
        by_cases hi : 1 + i < 2
        · simp only [hi, ↓reduceIte]; exact Nat.zero_le _
        · simp only [hi, ↓reduceIte]
          have h3 : 2 * alpha ≤ 3 * (1 + i) + dt := by omega
          have hmin : alpha ≤ (3 * (1 + i) + dt) / 2 := by omega
          have hm : D * alpha ≤ D * ((3 * (1 + i) + dt) / 2) := Nat.mul_le_mul_left D hmin
          rw [Nat.min_eq_right hm, show 1 + i = i + 1 by omega]; exact Nat.le_refl _
      have hs2 : sumUpTo (fun i => f (1 + i)) (N - 1) ≤ sumUpTo (fun j => D * alpha - S * (j + 1)) (N - 1) :=
        sumUpTo_mono _ _ hf_shift (N - 1)
      have htail := tail_s2_bound (D * alpha) S (N - 1) hS_pos
      by_cases hSr : S ≤ D * alpha
      · have hSr' : ¬(D * alpha < S) := by omega
        simp only [hSr', ↓reduceIte] at htail
        have ha_pos : 1 ≤ alpha := by
          by_cases ha0 : alpha = 0
          · subst ha0; rw [Nat.mul_zero] at hSr; exact False.elim (by omega)
          · omega
        have h2S3D : 2 * S ≤ 3 * D := Nat.le_of_lt hS
        have h46 : 4 * D * S ≤ 6 * D * D := by
          calc 4 * D * S = 2 * D * (2 * S) := by grind
            _ ≤ 2 * D * (3 * D) := Nat.mul_le_mul_left (2 * D) h2S3D
            _ = 6 * D * D := by grind
        have hcast64 : ((6 * D * D - 4 * D * S : Nat) : Int) = 6 * (D : Int) * D - 4 * D * S := by
          rw [Int.ofNat_sub h46]; grind
        have h_alg : 3 * (2 * (D * alpha) - S) * (2 * (D * alpha) - S) ≤
            2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
          have hDa_S : (S : Int) ≤ D * alpha := Int.ofNat_le.mpr hSr
          have hgap : (2 : Int) ≤ 4 * (dt : Int) - 4 * alpha + 6 := by omega
          have hid : 2 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) -
              3 * (2 * ((D : Int) * alpha) - S) * (2 * ((D : Int) * alpha) - S) =
              S * (2 * (D * alpha) * (4 * dt - 4 * alpha + 6) - 3 * S) := by grind
          have h2S_le : 2 * (S : Int) ≤ 2 * (D * alpha) := by omega
          have h2da : 4 * (S : Int) ≤ 2 * (D * alpha) * (4 * dt - 4 * alpha + 6) := by
            calc 4 * (S : Int) = (2 * S) * 2 := by grind
              _ ≤ (2 * (D * alpha)) * (4 * dt - 4 * alpha + 6) := Int.mul_le_mul h2S_le hgap (by omega) (by omega)
          have hpos : (0 : Int) ≤ S * (2 * (D * alpha) * (4 * dt - 4 * alpha + 6) - 3 * S) :=
            Int.mul_nonneg (by omega) (by omega)
          have h2r_c : ((2 * (D * alpha) - S : Nat) : Int) = 2 * ((D : Int) * alpha) - S := by
            rw [Int.ofNat_sub (by omega : S ≤ 2 * (D * alpha))]; grind
          have hrhs_c : ((2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) : Nat) : Int) =
              2 * ((6 * (D : Int) * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
            simp only [natCast_mul_eq, natCast_add_eq, hcast64]; grind
          have hlhs_c : ((3 * (2 * (D * alpha) - S) * (2 * (D * alpha) - S) : Nat) : Int) =
              3 * (2 * ((D : Int) * alpha) - S) * (2 * ((D : Int) * alpha) - S) := by
            have : ((3 * (2 * (D * alpha) - S) * (2 * (D * alpha) - S) : Nat) : Int) =
                3 * ((2 * (D * alpha) - S : Nat) : Int) * ((2 * (D * alpha) - S : Nat) : Int) := by grind
            rw [this, h2r_c]
          exact Int.ofNat_le.mp (Int.sub_nonneg.mp (by rw [hrhs_c, hlhs_c]; omega))
        have h12 : 2 * (12 * S * sumUpTo f N) ≤ 3 * (8 * S * sumUpTo (fun j => D * alpha - S * (j + 1)) (N - 1)) := by
          rw [hsplit1, hf0, Nat.zero_add]
          have := Nat.mul_le_mul_left (24 * S) hs2
          grind
        have h13 : 2 * (12 * S * sumUpTo f N) ≤ 2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
          calc 2 * (12 * S * sumUpTo f N)
              ≤ 3 * (8 * S * sumUpTo (fun j => D * alpha - S * (j + 1)) (N - 1)) := h12
            _ ≤ 3 * ((2 * (D * alpha) - S) * (2 * (D * alpha) - S)) := Nat.mul_le_mul_left 3 htail
            _ = 3 * (2 * (D * alpha) - S) * (2 * (D * alpha) - S) := by grind
            _ ≤ 2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := h_alg
        exact Nat.le_of_mul_le_mul_left h13 (by decide : 0 < 2)
      · have hSr' : D * alpha < S := by omega
        simp only [hSr', ↓reduceIte] at htail
        rw [hsplit1, hf0, Nat.zero_add]
        have hz : 8 * S * sumUpTo (fun i => f (1 + i)) (N - 1) = 0 := by
          have := Nat.mul_le_mul_left (8 * S) hs2
          omega
        have hz0 : sumUpTo (fun i => f (1 + i)) (N - 1) = 0 := by
          rcases Nat.mul_eq_zero.mp hz with h8s | hs0
          · omega
          · exact hs0
        rw [hz0, Nat.mul_zero]; exact Nat.zero_le _
  · let K := (2 * alpha - dt) / 3
    let rem := (2 * alpha - dt) % 3
    let M := max N (K + 1)
    have hrem : rem ≤ 2 := by dsimp [rem]; omega
    have hdiv : 2 * alpha = 3 * K + dt + rem := by dsimp [K, rem]; omega
    have hNM : N ≤ M := Nat.le_max_left N (K + 1)
    have hKM : K + 1 ≤ M := Nat.le_max_right N (K + 1)
    have hmonoM : sumUpTo f N ≤ sumUpTo f M := sumUpTo_mono_len f hNM
    have hsplit := sumUpTo_split f (K + 1) M hKM
    have hs1_eq : sumUpTo f (K + 1) = sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) (K + 1) := by
      have h1 : ∀ m, m < K + 1 → f m = (if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) := by
        intro m hm
        dsimp [f]
        by_cases hm2 : m < 2
        · simp only [hm2, ↓reduceIte]
        · simp only [hm2, ↓reduceIte]
          have hle : (3 * m + dt) / 2 ≤ alpha := by omega
          rw [Nat.min_eq_left (Nat.mul_le_mul_left D hle)]
      have hgen : ∀ n, n ≤ K + 1 →
          sumUpTo f n = sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) n := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n ih => rw [sumUpTo, sumUpTo, ih (by omega), h1 n (by omega)]
      exact hgen (K + 1) (Nat.le_refl _)
    have hs2_le : sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1)) ≤
        sumUpTo (fun j => (D * alpha - S * K) - S * (j + 1)) (M - (K + 1)) := by
      apply sumUpTo_mono
      intro j
      dsimp [f]
      by_cases hm2 : K + 1 + j < 2
      · simp only [hm2, ↓reduceIte]; exact Nat.zero_le _
      · simp only [hm2, ↓reduceIte]
        have hge : alpha ≤ (3 * (K + 1 + j) + dt) / 2 := by omega
        rw [Nat.min_eq_right (Nat.mul_le_mul_left D hge)]
        have hsub : D * alpha - S * (K + 1 + j) = (D * alpha - S * K) - S * (j + 1) := by
          rw [show S * (K + 1 + j) = S * K + S * (j + 1) by grind, Nat.sub_sub]
        rw [hsub]; exact Nat.le_refl _
    have htail := tail_s2_bound (D * alpha - S * K) S (M - (K + 1)) hS_pos
    have htail_ite : 8 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1)) ≤
        if S * (K + 1) ≤ D * alpha then
          (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S)
        else 0 := by
      have hm := Nat.mul_le_mul_left (8 * S) hs2_le
      by_cases hSr : S * (K + 1) ≤ D * alpha
      · have hnot : ¬(D * alpha - S * K < S) := by
          have : S * (K + 1) = S * K + S := by grind
          omega
        simp only [hnot, ↓reduceIte] at htail
        simp only [hSr, ↓reduceIte]; omega
      · have hyes : D * alpha - S * K < S := by
          have : S * (K + 1) = S * K + S := by grind
          omega
        simp only [hyes, ↓reduceIte] at htail
        simp only [hSr, ↓reduceIte]; omega
    suffices hM : 12 * S * sumUpTo f M ≤ (6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt by
      exact Nat.le_trans (Nat.mul_le_mul_left (12 * S) hmonoM) hM
    by_cases hK1 : K ≤ 1
    · have hs1_z : sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) (K + 1) = 0 := by
        have hk : K = 0 ∨ K = 1 := by omega
        rcases hk with hk0 | hk1
        · rw [hk0]; simp [sumUpTo]
        · rw [hk1]; simp [sumUpTo]
      have halg := abel_lowS_alg_Kle1_12 D S alpha dt K rem hS_pos hS hK1 hrem hdiv
      have htot : 2 * (12 * S * sumUpTo f M) ≤
          3 * (if S * (K + 1) ≤ D * alpha then
            (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
        rw [hsplit, hs1_eq, hs1_z, Nat.zero_add]
        have : 2 * (12 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) =
            3 * (8 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) := by grind
        rw [this]
        exact Nat.mul_le_mul_left 3 htail_ite
      have halg' : 3 * (if S * (K + 1) ≤ D * alpha then
          (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) ≤
          2 * ((6 * D * D - 4 * D * S) * alpha * alpha + 4 * D * S * alpha * dt) := by
        by_cases hSr : S * (K + 1) ≤ D * alpha <;> simp only [hSr, ↓reduceIte] at halg ⊢
        · have : 3 * ((2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S)) =
              3 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) := by grind
          rw [this]; exact halg
        · exact Nat.zero_le _
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans htot halg') (by decide : 0 < 2)
    · have hK2 : 2 ≤ K := by omega
      by_cases hdt0 : dt = 0
      · subst hdt0
        rw [Nat.mul_zero, Nat.add_zero]
        by_cases hDS : D ≤ S
        · have hs1 := prefix_s1_bound_dt0_leS D S hDS K
          simp only [show ¬(K ≤ 1) by omega, ↓reduceIte] at hs1
          have halg := abel_lowS_alg_dt0_leS_12 D S alpha K rem hS hK2 hrem (by omega)
          have h_ite_rw : (if S * (K + 1) ≤ D * alpha then
              6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) =
              6 * (if S * (K + 1) ≤ D * alpha then
                (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
            by_cases hSr : S * (K + 1) ≤ D * alpha <;> simp only [hSr, ↓reduceIte] <;> grind
          have h4_s : 4 * (12 * S * sumUpTo f M) ≤
              12 * S * (3 * D - 2 * S) * (K * K) +
              (if S * (K + 1) ≤ D * alpha then
                6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
            rw [hsplit, hs1_eq, Nat.mul_add, Nat.mul_add]
            have hs1_dt0 : sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + 0) / 2) - S * m) (K + 1) =
                sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1) := by
              simp only [Nat.add_zero]
            have ha1 : 4 * (12 * S * sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + 0) / 2) - S * m) (K + 1)) ≤
                12 * S * (3 * D - 2 * S) * (K * K) := by
              rw [hs1_dt0]
              have hmul := Nat.mul_le_mul_left (12 * S) hs1
              grind
            have ha2 : 4 * (12 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) ≤
                (if S * (K + 1) ≤ D * alpha then
                  6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
              rw [h_ite_rw]
              have : 4 * (12 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) =
                  6 * (8 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) := by grind
              rw [this]
              exact Nat.mul_le_mul_left 6 htail_ite
            exact Nat.add_le_add ha1 ha2
          exact Nat.le_of_mul_le_mul_left (Nat.le_trans h4_s halg) (by decide : 0 < 4)
        · have hSD : S ≤ D := by omega
          have hs1 := prefix_s1_bound_dt0_gtS D S hSD K
          simp only [show ¬(K ≤ 1) by omega, ↓reduceIte] at hs1
          have halg := abel_lowS_alg_dt0_gtS_12 D S alpha K rem hS_pos hSD hK2 hrem (by omega)
          have h_ite_rw : (if S * (K + 1) ≤ D * alpha then
              6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) =
              6 * (if S * (K + 1) ≤ D * alpha then
                (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
            by_cases hSr : S * (K + 1) ≤ D * alpha <;> simp only [hSr, ↓reduceIte] <;> grind
          have h4_s : 4 * (12 * S * sumUpTo f M) ≤
              12 * S * (D * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) +
              (if S * (K + 1) ≤ D * alpha then
                6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
            rw [hsplit, hs1_eq, Nat.mul_add, Nat.mul_add]
            have hs1_dt0 : sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + 0) / 2) - S * m) (K + 1) =
                sumUpTo (fun m => if m < 2 then 0 else D * (3 * m / 2) - S * m) (K + 1) := by
              simp only [Nat.add_zero]
            have ha1 : 4 * (12 * S * sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + 0) / 2) - S * m) (K + 1)) ≤
                12 * S * (D * (3 * K * K + 2 * K - 4) - 2 * S * (K * K + K - 2)) := by
              rw [hs1_dt0]
              have hmul := Nat.mul_le_mul_left (12 * S) hs1
              grind
            have ha2 : 4 * (12 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) ≤
                (if S * (K + 1) ≤ D * alpha then
                  6 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
              rw [h_ite_rw]
              have : 4 * (12 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) =
                  6 * (8 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) := by grind
              rw [this]
              exact Nat.mul_le_mul_left 6 htail_ite
            exact Nat.add_le_add ha1 ha2
          exact Nat.le_of_mul_le_mul_left (Nat.le_trans h4_s halg) (by decide : 0 < 4)
      · have hdt1 : 1 ≤ dt := by omega
        have hs1 := prefix_s1_bound_dtpos D S dt hS K
        simp only [show ¬(K ≤ 1) by omega, ↓reduceIte] at hs1
        have halg := abel_lowS_alg_dtpos_12 D S alpha dt K rem hS_pos hS hdt1 hK2 hrem hdiv
        have h_ite_rw : (if S * (K + 1) ≤ D * alpha then
            3 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) =
            3 * (if S * (K + 1) ≤ D * alpha then
              (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
          by_cases hSr : S * (K + 1) ≤ D * alpha <;> simp only [hSr, ↓reduceIte] <;> grind
        have h2_s : 2 * (12 * S * sumUpTo f M) ≤
            12 * S * ((3 * D - 2 * S) * (K * (K + 1) / 2 - 1) + (K - 1) * (D * dt)) +
              (if S * (K + 1) ≤ D * alpha then
                3 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
          rw [hsplit, hs1_eq, Nat.mul_add, Nat.mul_add]
          have ha1 : 2 * (12 * S * sumUpTo (fun m => if m < 2 then 0 else D * ((3 * m + dt) / 2) - S * m) (K + 1)) ≤
              12 * S * ((3 * D - 2 * S) * (K * (K + 1) / 2 - 1) + (K - 1) * (D * dt)) := by
            have := Nat.mul_le_mul_left (12 * S) hs1; grind
          have ha2 : 2 * (12 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) ≤
              (if S * (K + 1) ≤ D * alpha then
                3 * (2 * (D * alpha - S * K) - S) * (2 * (D * alpha - S * K) - S) else 0) := by
            rw [h_ite_rw]
            have : 2 * (12 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) =
                3 * (8 * S * sumUpTo (fun j => f (K + 1 + j)) (M - (K + 1))) := by grind
            rw [this]
            exact Nat.mul_le_mul_left 3 htail_ite
          exact Nat.add_le_add ha1 ha2
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2_s halg) (by decide : 0 < 2)

theorem abel_highS_nat (D S dt alpha N : Nat) (hS_pos : 0 < S) (hS : 3 * D ≤ 2 * S) :
    2 * S * sumUpTo (fun m => if m < 2 then 0 else min (D * ((3 * m + dt) / 2)) (D * alpha) - S * m) N ≤
      D * D * dt * alpha := by
  let f := fun m => if m < 2 then 0 else min (D * ((3 * m + dt) / 2)) (D * alpha) - S * m
  let q := (D * alpha) / S
  have hzero : ∀ m, q + 1 ≤ m → f m = 0 := by
    intro m hm
    dsimp [f]
    by_cases hm2 : m < 2
    · simp only [hm2, ↓reduceIte]
    · simp only [hm2, ↓reduceIte]
      have hdm : D * alpha < S * m := by
        have hlt : D * alpha < S * (q + 1) := by
          have hmod := Nat.div_add_mod (D * alpha) S
          have hmlt := Nat.mod_lt (D * alpha) hS_pos
          dsimp [q]; grind
        have hmul : S * (q + 1) ≤ S * m := Nat.mul_le_mul_left S hm
        omega
      have hmin : min (D * ((3 * m + dt) / 2)) (D * alpha) ≤ D * alpha := Nat.min_le_right _ _
      omega
  have hconst : ∀ n, q + 1 ≤ n → sumUpTo f n = sumUpTo f (q + 1) := by
    intro n hn
    induction n with
    | zero => exact False.elim (Nat.not_succ_le_zero q hn)
    | succ n ih =>
      by_cases hqn : q + 1 ≤ n
      · rw [sumUpTo, ih hqn, hzero n hqn, Nat.add_zero]
      · have : n + 1 = q + 1 := by omega
        rw [this]
  have hle_q : sumUpTo f N ≤ sumUpTo f (q + 1) := by
    by_cases hN : q + 1 ≤ N
    · rw [hconst N hN]; exact Nat.le_refl _
    · exact sumUpTo_mono_len f (by omega)
  have hterm : ∀ m, 2 * f m ≤ D * dt := by
    intro m
    dsimp [f]
    by_cases hm2 : m < 2
    · simp only [hm2, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
    · simp only [hm2, ↓reduceIte]
      have hmin : min (D * ((3 * m + dt) / 2)) (D * alpha) ≤ D * ((3 * m + dt) / 2) := Nat.min_le_left _ _
      have hsub_le : min (D * ((3 * m + dt) / 2)) (D * alpha) - S * m ≤ D * ((3 * m + dt) / 2) - S * m :=
        Nat.sub_le_sub_right hmin _
      have hdiv : 2 * ((3 * m + dt) / 2) ≤ 3 * m + dt := Nat.mul_div_le _ 2
      have hmul : 2 * (D * ((3 * m + dt) / 2)) ≤ 3 * D * m + D * dt := by
        calc 2 * (D * ((3 * m + dt) / 2)) = D * (2 * ((3 * m + dt) / 2)) := by grind
          _ ≤ D * (3 * m + dt) := Nat.mul_le_mul_left D hdiv
          _ = 3 * D * m + D * dt := by grind
      have h32 : 3 * D * m ≤ 2 * S * m := Nat.mul_le_mul_right m hS
      have h2m : 2 * (D * ((3 * m + dt) / 2) - S * m) ≤ D * dt := by
        by_cases hsm : S * m ≤ D * ((3 * m + dt) / 2)
        · have hs : 2 * (D * ((3 * m + dt) / 2) - S * m) =
              2 * (D * ((3 * m + dt) / 2)) - 2 * (S * m) := Nat.mul_sub_left_distrib _ _ _
          have hs2 : 2 * (S * m) = 2 * S * m := by grind
          omega
        · have hz : D * ((3 * m + dt) / 2) - S * m = 0 := by omega
          rw [hz, Nat.mul_zero]; exact Nat.zero_le _
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hsub_le) h2m
  have hf0 : f 0 = 0 := rfl
  have hsum_q : 2 * sumUpTo f (q + 1) ≤ q * (D * dt) := by
    have hsplit0 : ∀ k, sumUpTo f (k + 1) = sumUpTo (fun j => f (j + 1)) k := by
      intro k
      induction k with
      | zero => simp [sumUpTo, hf0]
      | succ k ih => rw [sumUpTo, ih, sumUpTo]
    rw [hsplit0]
    clear hzero hconst hle_q
    induction q with
    | zero => simp [sumUpTo]
    | succ q ih =>
      rw [sumUpTo, Nat.mul_add]
      have ht := hterm (q + 1)
      have hrhs : q * (D * dt) + D * dt = (q + 1) * (D * dt) := by grind
      omega
  have hSq : S * q ≤ D * alpha := Nat.mul_div_le (D * alpha) S
  calc 2 * S * sumUpTo f N
      ≤ 2 * S * sumUpTo f (q + 1) := Nat.mul_le_mul_left _ hle_q
    _ = S * (2 * sumUpTo f (q + 1)) := by grind
    _ ≤ S * (q * (D * dt)) := Nat.mul_le_mul_left S hsum_q
    _ = (S * q) * (D * dt) := by grind
    _ ≤ (D * alpha) * (D * dt) := Nat.mul_le_mul_right (D * dt) hSq
    _ = D * D * dt * alpha := by grind

theorem sumUpTo_telescope (δ : Nat → Nat) (hδ : ∀ a, δ (a + 1) ≤ δ a) (d : Nat) :
    sumUpTo (fun a => δ a - δ (a + 1)) d ≤ δ 0 := by
  have hinv : ∀ k, sumUpTo (fun a => δ a - δ (a + 1)) k + δ k = δ 0 := by
    intro k
    induction k with
    | zero => simp [sumUpTo]
    | succ k ihk =>
      rw [sumUpTo]
      have hstep := hδ k
      omega
  have h := hinv d
  omega

theorem linear_interp_of_endpoints (A B : Int) (jn jd t j : Int)
    (hjd : 0 < jd) (hlo : jn ≤ j * jd) (hhi : j ≤ t)
    (h1 : 0 ≤ A * jn + B * jd) (h2 : 0 ≤ A * (t * jd) + B * jd) :
    0 ≤ A * j + B := by
  let W : Int := j * jd - jn
  let V : Int := t * jd - j * jd
  have hW : 0 ≤ W := by dsimp [W]; omega
  have hV : 0 ≤ V := by
    dsimp [V]
    have : j * jd ≤ t * jd := Int.mul_le_mul_of_nonneg_right hhi (by omega)
    omega
  have hsum_pos : 0 < W + V ∨ (W = 0 ∧ V = 0) := by omega
  rcases hsum_pos with hpos | ⟨hW0, _⟩
  · have hid : (W + V) * (A * (j * jd) + B * jd) =
        V * (A * jn + B * jd) + W * (A * (t * jd) + B * jd) := by
      dsimp [W, V]; grind
    have hrhs : 0 ≤ V * (A * jn + B * jd) + W * (A * (t * jd) + B * jd) :=
      Int.add_nonneg (Int.mul_nonneg hV h1) (Int.mul_nonneg hW h2)
    have hjd_mul : (W + V) * (A * (j * jd) + B * jd) = ((W + V) * jd) * (A * j + B) := by grind
    have hfac_pos : 0 < (W + V) * jd := Int.mul_pos hpos hjd
    have hgood : 0 ≤ ((W + V) * jd) * (A * j + B) := by rw [← hjd_mul, hid]; exact hrhs
    by_cases hgoal : 0 ≤ A * j + B
    · exact hgoal
    · have hneg : A * j + B ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ (W + V) * jd)
      have hneg1 : ((W + V) * jd) * (A * j + B) ≤ -((W + V) * jd) := by
        have : ((W + V) * jd) * (-1) = -((W + V) * jd) := by grind
        rw [this] at hmul; exact hmul
      exact False.elim (by omega)
  · have hjeq : j * jd = jn := by dsimp [W] at hW0; omega
    have h1' : 0 ≤ jd * (A * j + B) := by
      have : jd * (A * j + B) = A * (j * jd) + B * jd := by grind
      rw [this, hjeq]; exact h1
    by_cases hgoal : 0 ≤ A * j + B
    · exact hgoal
    · have hneg : A * j + B ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ jd)
      have hneg1 : jd * (A * j + B) ≤ -jd := by
        have : jd * (-1) = -jd := by grind
        rw [this] at hmul; exact hmul
      exact False.elim (by omega)

theorem concave_interp_of_endpoints (c2 c1 c0 : Int) (hc2 : 0 ≤ c2) (jn jd t j : Int)
    (hjd : 0 < jd) (hlo : jn ≤ j * jd) (hhi : j ≤ t)
    (h1 : 0 ≤ -(c2 * jn * jn) + c1 * jn * jd - c0 * jd * jd)
    (h2 : 0 ≤ -(c2 * t * t) + c1 * t - c0) :
    0 ≤ -(c2 * j * j) + c1 * j - c0 := by
  let W : Int := j * jd - jn
  let V : Int := t * jd - j * jd
  have hW : 0 ≤ W := by dsimp [W]; omega
  have hV : 0 ≤ V := by
    dsimp [V]
    have : j * jd ≤ t * jd := Int.mul_le_mul_of_nonneg_right hhi (by omega)
    omega
  have h2_scaled : 0 ≤ -(c2 * (t * jd) * (t * jd)) + c1 * (t * jd) * jd - c0 * jd * jd := by
    have : -(c2 * (t * jd) * (t * jd)) + c1 * (t * jd) * jd - c0 * jd * jd =
        (jd * jd) * (-(c2 * t * t) + c1 * t - c0) := by grind
    rw [this]
    exact Int.mul_nonneg (int_sq_nonneg jd) h2
  have hsum_pos : 0 < W + V ∨ (W = 0 ∧ V = 0) := by omega
  rcases hsum_pos with hpos | ⟨_, hV0⟩
  · have hid : (W + V) * ((jd * jd) * (-(c2 * j * j) + c1 * j - c0)) =
        V * (-(c2 * jn * jn) + c1 * jn * jd - c0 * jd * jd) +
        W * (-(c2 * (t * jd) * (t * jd)) + c1 * (t * jd) * jd - c0 * jd * jd) +
        c2 * V * W * (W + V) := by
      dsimp [W, V]; grind
    have hc2_term : 0 ≤ c2 * V * W * (W + V) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hc2 hV) hW) (by omega)
    have hrhs : 0 ≤ V * (-(c2 * jn * jn) + c1 * jn * jd - c0 * jd * jd) +
        W * (-(c2 * (t * jd) * (t * jd)) + c1 * (t * jd) * jd - c0 * jd * jd) +
        c2 * V * W * (W + V) :=
      Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hV h1) (Int.mul_nonneg hW h2_scaled)) hc2_term
    have hfac_pos : 0 < (W + V) * (jd * jd) := Int.mul_pos hpos (Int.mul_pos hjd hjd)
    by_cases hgoal : 0 ≤ -(c2 * j * j) + c1 * j - c0
    · exact hgoal
    · have hneg : -(c2 * j * j) + c1 * j - c0 ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ (W + V) * (jd * jd))
      have hneg1 : ((W + V) * (jd * jd)) * (-(c2 * j * j) + c1 * j - c0) ≤ -((W + V) * (jd * jd)) := by
        have : ((W + V) * (jd * jd)) * (-1) = -((W + V) * (jd * jd)) := by grind
        rw [this] at hmul; exact hmul
      have hmul_assoc : ((W + V) * (jd * jd)) * (-(c2 * j * j) + c1 * j - c0) =
          (W + V) * ((jd * jd) * (-(c2 * j * j) + c1 * j - c0)) := by grind
      exact False.elim (by omega)
  · have hjeq : t = j := by
      have : (t - j) * jd = 0 := by dsimp [V] at hV0; grind
      rcases Int.mul_eq_zero.mp this with h0 | hjd0
      · omega
      · omega
    subst hjeq; exact h2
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


theorem drop_eq_getD_cons {α : Type} (d : α) :
    ∀ (L : List α) (a : Nat), a < L.length → L.drop a = L.getD a d :: L.drop (a + 1)
  | [], _, ha => by simp at ha
  | _ :: xs, 0, _ => rfl
  | _ :: xs, a + 1, ha => by
    simp only [List.length_cons] at ha
    simpa [List.drop_succ_cons, List.getD_cons_succ] using drop_eq_getD_cons d xs a (by omega)

theorem take_drop_map_eq_range {α β : Type} (d : α) (f : α → β) :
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

theorem tuple_pairs_props {p ℓ j : Nat}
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

theorem finish_embed_with_matching {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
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


theorem step_win_of_cs_quad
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
    s' * S_win * S_win + A * S_win + B_tot ≤ C_co * δ_a := by
  have htang : j * dm * (j * dm - w) + (2 * j * dm - w) * S_win + S_win * S_win ≤ w * totalW := by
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
    rw [h1]; exact hcs
  have h1 : s' * (w * totalW) ≤ w * (j * (j - 1) * E_L) := by
    have ha1 := Nat.mul_le_mul_left w havg
    have hx : s' * (w * totalW) = w * (s' * totalW) := by grind
    omega
  have h2 : w * j * (j - 1) * E_L ≤ w * j * (j - 1) * (α * dm + β + α * δ_a) := by
    have hle : E_L ≤ α * dm + β + α * δ_a := by rw [hUa, Nat.mul_add] at hE1_fail; grind
    exact Nat.mul_le_mul_left _ hle
  have h3 := Nat.mul_le_mul_left s' htang
  have hx1 : w * (j * (j - 1) * E_L) = w * j * (j - 1) * E_L := by grind
  have hmul_E : s' * (j * dm * (j * dm - w) + (2 * j * dm - w) * S_win + S_win * S_win) ≤
      w * j * (j - 1) * (α * dm + β + α * δ_a) := by omega
  have hBtot_eq : B_tot + j * w * (j - 1) * (α * dm + β) = s' * j * dm * (j * dm - w) := by
    have hj_le := Nat.mul_le_mul_left j hBase_pos
    rw [hBtot_def, hBj_def, Nat.mul_sub_left_distrib]
    have ha : j * (w * (j - 1) * (α * dm + β)) = j * w * (j - 1) * (α * dm + β) := by grind
    have hb : j * (s' * dm * (j * dm - w)) = s' * j * dm * (j * dm - w) := by grind
    omega
  have hC_eq : C_co = w * j * (j - 1) * α := by rw [hCco_def, hCj_def]; grind
  have hL_exp : s' * (j * dm * (j * dm - w) + (2 * j * dm - w) * S_win + S_win * S_win) =
      s' * j * dm * (j * dm - w) + A * S_win + s' * S_win * S_win := by
    rw [hA_def]; grind
  have hR_exp : w * j * (j - 1) * (α * dm + β + α * δ_a) =
      j * w * (j - 1) * (α * dm + β) + C_co * δ_a := by
    rw [hC_eq, Nat.mul_add]
    have hx : w * j * (j - 1) * (α * dm + β) = j * w * (j - 1) * (α * dm + β) := by grind
    have hy : w * j * (j - 1) * (α * δ_a) = w * j * (j - 1) * α * δ_a := by grind
    omega
  rw [hL_exp, hR_exp, ← hBtot_eq] at hmul_E
  omega

theorem pair_deg_ge_of_adj {p : Nat} (R : SimpleGraph p) (W : List (Fin p))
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

theorem r1_eq_dm_sub_M (p M r' d0 dm : Nat)
    (h1 : d0 = r' - 1) (h2 : d0 = p - 3 * M) (h3 : dm = p - 2 * M) :
    r' - 1 = dm - M := by
  omega

theorem d0_le_dm_sub_M (p M d0 dm : Nat)
    (h2 : d0 = p - 3 * M) (h3 : dm = p - 2 * M) :
    d0 ≤ dm - M := by
  omega

theorem el_gt_branch1 (w j r' s' dm totalW E_L : Nat)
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

theorem min_le_q_sub_j (M t mf q d j m_step : Nat)
    (h1 : mf + q = M) (h2 : j = t - mf) (h3 : d = q - j) (h4 : m_step = min (M - t) (j - 1))
    (hmf : mf < t - 1) (htM : t < M) :
    m_step ≤ d := by
  omega

theorem pos_of_three_mul_pos (n : Nat) (h : 0 < 3 * n) : 0 < n := by
  omega

theorem embed_core_subcase_3_1 {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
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


/-! ## Section 5b: Fast O(N) Linear-Factor Multiplier (`mulLin5`) -/

def sc1 (c : Nat) : P1 → P1 := List.map (c * ·)
def sc2 (c : Nat) : P2 → P2 := List.map (sc1 c)
def sc3 (c : Nat) : P3 → P3 := List.map (sc2 c)
def sc4 (c : Nat) : P4 → P4 := List.map (sc3 c)
def fsc5 (c : Nat) (p : P5) : P5 := if c == 0 then [] else List.map (sc4 c) p
def x0Mul : P5 → P5 := List.map (List.map (List.map (List.map (fun l => 0 :: l))))
def x1Mul : P5 → P5 := List.map (List.map (List.map (fun l => [] :: l)))
def x2Mul : P5 → P5 := List.map (List.map (fun l => [] :: l))
def x3Mul : P5 → P5 := List.map (fun l => [] :: l)
def x4Mul (p : P5) : P5 := [] :: p

def mulLin5 (a0 a1 a2 a3 a4 k : Nat) (p : P5) : P5 :=
  let r := fsc5 k p
  let r := if a0 == 0 then r else add5 r (fsc5 a0 (x0Mul p))
  let r := if a1 == 0 then r else add5 r (fsc5 a1 (x1Mul p))
  let r := if a2 == 0 then r else add5 r (fsc5 a2 (x2Mul p))
  let r := if a3 == 0 then r else add5 r (fsc5 a3 (x3Mul p))
  if a4 == 0 then r else add5 r (fsc5 a4 (x4Mul p))

theorem lEval_map_mul {α : Type} (ev : α → Nat) (f : α → α) (c x : Nat)
    (hf : ∀ a, ev (f a) = c * ev a) :
    ∀ p : List α, lEval ev x (p.map f) = c * lEval ev x p
  | [] => by simp [lEval]
  | a :: as => by
    simp only [List.map_cons, lEval, hf, lEval_map_mul ev f c x hf as]
    grind

theorem ev1_sc1 (x0 c : Nat) (p : P1) : ev1 x0 (sc1 c p) = c * ev1 x0 p :=
  lEval_map_mul id (c * ·) c x0 (fun _ => rfl) p
theorem ev2_sc2 (x0 x1 c : Nat) (p : P2) : ev2 x0 x1 (sc2 c p) = c * ev2 x0 x1 p :=
  lEval_map_mul (ev1 x0) (sc1 c) c x1 (ev1_sc1 x0 c) p
theorem ev3_sc3 (x0 x1 x2 c : Nat) (p : P3) : ev3 x0 x1 x2 (sc3 c p) = c * ev3 x0 x1 x2 p :=
  lEval_map_mul (ev2 x0 x1) (sc2 c) c x2 (ev2_sc2 x0 x1 c) p
theorem ev4_sc4 (x0 x1 x2 x3 c : Nat) (p : P4) : ev4 x0 x1 x2 x3 (sc4 c p) = c * ev4 x0 x1 x2 x3 p :=
  lEval_map_mul (ev3 x0 x1 x2) (sc3 c) c x3 (ev3_sc3 x0 x1 x2 c) p
theorem ev5_fsc5 (x0 x1 x2 x3 x4 c : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (fsc5 c p) = c * ev5 x0 x1 x2 x3 x4 p := by
  dsimp only [fsc5]
  by_cases hc : c = 0
  · subst hc; simp [ev5, lEval]
  · have hbeq : (c == 0) = false := by
      cases heq : (c == 0)
      · rfl
      · exact False.elim (hc (Nat.beq_eq.mp heq))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact lEval_map_mul (ev4 x0 x1 x2 x3) (sc4 c) c x4 (ev4_sc4 x0 x1 x2 x3 c) p

theorem ev5_x0Mul (x0 x1 x2 x3 x4 : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (x0Mul p) = x0 * ev5 x0 x1 x2 x3 x4 p :=
  lEval_map_mul _ _ x0 x4 (fun p4 =>
    lEval_map_mul _ _ x0 x3 (fun p3 =>
      lEval_map_mul _ _ x0 x2 (fun p2 =>
        lEval_map_mul _ _ x0 x1 (fun p1 => by simp [ev1, lEval]) p2) p3) p4) p

theorem ev5_x1Mul (x0 x1 x2 x3 x4 : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (x1Mul p) = x1 * ev5 x0 x1 x2 x3 x4 p :=
  lEval_map_mul _ _ x1 x4 (fun p4 =>
    lEval_map_mul _ _ x1 x3 (fun p3 =>
      lEval_map_mul _ _ x1 x2 (fun p2 => by simp [ev2, ev1, lEval]) p3) p4) p

theorem ev5_x2Mul (x0 x1 x2 x3 x4 : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (x2Mul p) = x2 * ev5 x0 x1 x2 x3 x4 p :=
  lEval_map_mul _ _ x2 x4 (fun p4 =>
    lEval_map_mul _ _ x2 x3 (fun p3 => by simp [ev3, ev2, lEval]) p4) p

theorem ev5_x3Mul (x0 x1 x2 x3 x4 : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (x3Mul p) = x3 * ev5 x0 x1 x2 x3 x4 p :=
  lEval_map_mul _ _ x3 x4 (fun p4 => by simp [ev4, ev3, lEval]) p

theorem ev5_x4Mul (x0 x1 x2 x3 x4 : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (x4Mul p) = x4 * ev5 x0 x1 x2 x3 x4 p := by
  simp [x4Mul, ev5, ev4, lEval]

theorem ev5_mulLin5 (x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 k : Nat) (p : P5) :
    ev5 x0 x1 x2 x3 x4 (mulLin5 a0 a1 a2 a3 a4 k p) =
    (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 + k) * ev5 x0 x1 x2 x3 x4 p := by
  dsimp only [mulLin5]
  have hstep : ∀ (a : Nat) (r q : P5),
      ev5 x0 x1 x2 x3 x4 (if a == 0 then r else add5 r (fsc5 a q)) =
      ev5 x0 x1 x2 x3 x4 r + a * ev5 x0 x1 x2 x3 x4 q := by
    intro a r q
    by_cases ha : a = 0
    · subst ha; simp
    · have hbeq : (a == 0) = false := by
        cases heq : (a == 0)
        · rfl
        · exact False.elim (ha (Nat.beq_eq.mp heq))
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ev5_add, ev5_fsc5]
  rw [hstep, hstep, hstep, hstep, hstep, ev5_fsc5,
      ev5_x0Mul, ev5_x1Mul, ev5_x2Mul, ev5_x3Mul, ev5_x4Mul]
  grind


end Erdos1182LowerBound

end
