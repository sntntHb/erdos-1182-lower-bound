module

public import Erdos1182LowerBound.Part1
public import Erdos1182LowerBound.Part2

/-!
# Erdős Problem #1182 (v3.0.0): Unconditional World-Record Lower Bound `43 * F(n) ≥ 51 * n - 46` (`c = 43/4 = 10.75`)

Formalized in pure Lean 4.36.0 core with zero external imports and only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We prove that for every `n ≥ 4`, every connected simple graph `G` on `n` vertices with
`43 * e(G) ≤ 51 * n - 4` (equivalently `e(G) ≤ n + ⌊4 * (2n - 1) / 43⌋`) is `3`-good:
every triangle-free simple graph `R` on `2n - 1` vertices contains `G` in its complement `Rᶜ`.
In particular, for all `n ≥ 4`, `43 * F(n) ≥ 51 * n - 46` (`≈ 1.186047 n`), strictly beating:
- `7/6 n` for all `n ≥ 56` (`6 * F(n) > 7 * n`)
- `13/11 n` (v2.0.0) for all `n ≥ 254` (`11 * F(n) > 13 * n`)
- `32/27 n` (internal V3) for all `n ≥ 1243` (`27 * F(n) > 32 * n`)
- `639/539 n` (internal V4) for all `n ≥ 2067` (`539 * F(n) > 639 * n`) and at `n = 22` (`F(22) ≥ 26`).
Note: Brandt's conjectured full lower bound `2n < F(n)` remains OPEN.
-/

@[expose] public section

namespace Erdos1182LowerBound


/-! ## Section 6: Core Embedding Theorem (`43 * k ≤ 4 * p`) and Section 7: World Record Theorems (`43 * F(n) ≥ 51 * n - 46`) -/

theorem beta_factor_eq (s st t M r r' s' d0 : Nat)
    (h1 : s' + st = s) (h2 : r + M = t + s) (h3 : r' + st = r)
    (_h4 : d0 + 1 < r') (_h5 : t < M) :
    (s' - (r' - 1 - d0)) * d0 = (M - t + 1 + d0) * d0 := by
  congr 1; omega

theorem getD_drop_eq {α : Type} (d : α) : ∀ (L : List α) (a i : Nat),
    (L.drop a).getD i d = L.getD (a + i) d
  | _, 0, _ => by simp
  | [], _ + 1, _ => by simp
  | _ :: xs, a + 1, i => by
    simp only [List.drop_succ_cons, getD_drop_eq d xs a i]
    rw [show a + 1 + i = a + i + 1 by omega]; rfl

theorem getD_take_lt {α : Type} (d : α) : ∀ (L : List α) (j i : Nat), i < j →
    (L.take j).getD i d = L.getD i d
  | [], _, _, _ => by simp
  | _ :: _, 0, i, hi => by omega
  | _ :: _, _ + 1, 0, _ => by simp
  | _ :: xs, j + 1, i + 1, hi => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact getD_take_lt d xs j i (by omega)

theorem sumUpTo_congr (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i = g i) → sumUpTo f n = sumUpTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumUpTo, sumUpTo, sumUpTo_congr f g n (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

theorem filter_false_nil {α : Type} : ∀ L : List α, L.filter (fun _ => false) = []
  | [] => rfl
  | _ :: xs => filter_false_nil xs

theorem filter_step_lt_succ {α : Type} (idx : α → Nat) (m : Nat) : ∀ C : List α,
    (C.filter fun u => decide (idx u < m)).length + (C.filter fun u => decide (idx u = m)).length =
      (C.filter fun u => decide (idx u < m + 1)).length
  | [] => rfl
  | u :: us => by
    have ih := filter_step_lt_succ idx m us
    by_cases h1 : idx u < m
    · have heq1 : decide (idx u < m) = true := decide_eq_true h1
      have heq2 : decide (idx u = m) = false := decide_eq_false (by omega : idx u ≠ m)
      have heq3 : decide (idx u < m + 1) = true := decide_eq_true (by omega : idx u < m + 1)
      rw [List.filter_cons, heq1, List.filter_cons, heq2, List.filter_cons, heq3]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases h2 : idx u = m
      · have heq1 : decide (idx u < m) = false := decide_eq_false h1
        have heq2 : decide (idx u = m) = true := decide_eq_true h2
        have heq3 : decide (idx u < m + 1) = true := decide_eq_true (by omega : idx u < m + 1)
        rw [List.filter_cons, heq1, List.filter_cons, heq2, List.filter_cons, heq3]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have heq1 : decide (idx u < m) = false := decide_eq_false h1
        have heq2 : decide (idx u = m) = false := decide_eq_false h2
        have heq3 : decide (idx u < m + 1) = false := decide_eq_false (by omega : ¬ (idx u < m + 1))
        rw [List.filter_cons, heq1, List.filter_cons, heq2, List.filter_cons, heq3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem sumUpTo_bucket_count {α : Type} (C : List α) (idx : α → Nat) :
    ∀ m, sumUpTo (fun i => (C.filter fun u => decide (idx u = i)).length) m =
      (C.filter fun u => decide (idx u < m)).length
  | 0 => by
    have hf : (C.filter fun u => decide (idx u < 0)) = [] := by
      have : (fun u => decide (idx u < 0)) = (fun _ => false) := funext fun u => decide_eq_false (Nat.not_lt_zero _)
      rw [this]; exact filter_false_nil C
    rw [sumUpTo, hf]; rfl
  | m + 1 => by
    rw [sumUpTo, sumUpTo_bucket_count C idx m, filter_step_lt_succ idx m C]

theorem filter_weight_lt_succ {α : Type} (idx : α → Nat) (g : Nat → Nat) (m : Nat) : ∀ C : List α,
    ((C.filter fun u => decide (idx u < m)).map fun u => g (idx u)).sum +
      (C.filter fun u => decide (idx u = m)).length * g m =
      ((C.filter fun u => decide (idx u < m + 1)).map fun u => g (idx u)).sum
  | [] => by simp
  | u :: us => by
    have ih := filter_weight_lt_succ idx g m us
    by_cases h1 : idx u < m
    · have heq1 : decide (idx u < m) = true := decide_eq_true h1
      have heq2 : decide (idx u = m) = false := decide_eq_false (by omega : idx u ≠ m)
      have heq3 : decide (idx u < m + 1) = true := decide_eq_true (by omega : idx u < m + 1)
      rw [List.filter_cons, heq1, List.filter_cons, heq2, List.filter_cons, heq3]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · by_cases h2 : idx u = m
      · have heq1 : decide (idx u < m) = false := decide_eq_false h1
        have heq2 : decide (idx u = m) = true := decide_eq_true h2
        have heq3 : decide (idx u < m + 1) = true := decide_eq_true (by omega : idx u < m + 1)
        rw [List.filter_cons, heq1, List.filter_cons, heq2, List.filter_cons, heq3]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons, h2,
          Nat.add_mul, Nat.one_mul]
        omega
      · have heq1 : decide (idx u < m) = false := decide_eq_false h1
        have heq2 : decide (idx u = m) = false := decide_eq_false h2
        have heq3 : decide (idx u < m + 1) = false := decide_eq_false (by omega : ¬ (idx u < m + 1))
        rw [List.filter_cons, heq1, List.filter_cons, heq2, List.filter_cons, heq3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem sumUpTo_bucket_weight {α : Type} (C : List α) (idx : α → Nat) (g : Nat → Nat) (j : Nat)
    (hlt : ∀ u ∈ C, idx u < j) :
    sumUpTo (fun i => (C.filter fun u => decide (idx u = i)).length * g i) j =
      (C.map fun u => g (idx u)).sum := by
  have hgen : ∀ m, sumUpTo (fun i => (C.filter fun u => decide (idx u = i)).length * g i) m =
      ((C.filter fun u => decide (idx u < m)).map fun u => g (idx u)).sum := by
    intro m
    induction m with
    | zero =>
      have hf : (C.filter fun u => decide (idx u < 0)) = [] := by
        have : (fun u => decide (idx u < 0)) = (fun _ => false) := funext fun u => decide_eq_false (Nat.not_lt_zero _)
        rw [this]; exact filter_false_nil C
      rw [sumUpTo, hf]; rfl
    | succ m ih =>
      rw [sumUpTo, ih, filter_weight_lt_succ idx g m C]
  rw [hgen j]
  have hfull : C.filter (fun u => decide (idx u < j)) = C := by
    clear hgen
    revert hlt
    induction C with
    | nil => intro _; rfl
    | cons u us ih =>
      intro hlt'
      have hu := decide_eq_true (hlt' u List.mem_cons_self)
      rw [List.filter_cons, hu]
      simp only [↓reduceIte]
      exact congrArg (u :: ·) (ih (fun v hv => hlt' v (List.mem_cons_of_mem _ hv)))
  rw [hfull]

theorem sumUpTo_eq_list_range (f : Nat → Nat) : ∀ n,
    sumUpTo f n = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    rw [sumUpTo, sumUpTo_eq_list_range f n, List.range_succ, List.map_append, List.sum_append]
    simp

theorem map_nodup_of_injOn {α β : Type} (f : α → β) : ∀ (L : List α),
    L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, map_nodup_of_injOn f xs hnd'.2 fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hxy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) heq
    subst hxy
    exact hnd'.1 hy

theorem hwin_regimeB_alg (s' j dm eps b2 D S_num lhs0_num mxQ B0_num E_L totalW S_win sumW : Nat)
    (hS_pos : 0 < S_num) (hmx_lt : mxQ * D < lhs0_num)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * (dm - eps) - b2))
    (hlhs_eq : lhs0_num = s' * (j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * j * dm))
    (hB0_eq : B0_num = lhs0_num - mxQ * D)
    (hms : j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) + 4 * (j * (dm - eps)) * S_win ≤
        4 * b2 * totalW + 4 * b2 * j * dm + 4 * b2 * S_win)
    (havg : s' * totalW ≤ j * (j - 1) * E_L)
    (hEL : E_L ≤ mxQ + sumW) :
    B0_num + S_num * S_win ≤ D * sumW := by
  have hmul_s' := Nat.mul_le_mul_left s' hms
  have hD_avg : s' * (4 * b2 * totalW) ≤ D * E_L := by
    rw [hD_eq]
    have h1 : 4 * b2 * (s' * totalW) ≤ 4 * b2 * (j * (j - 1) * E_L) :=
      Nat.mul_le_mul_left (4 * b2) havg
    have hx1 : s' * (4 * b2 * totalW) = 4 * b2 * (s' * totalW) := by grind
    have hx2 : 4 * b2 * (j * (j - 1) * E_L) = 4 * b2 * j * (j - 1) * E_L := by grind
    omega
  have hDE_le : D * E_L ≤ mxQ * D + D * sumW := by
    have h1 := Nat.mul_le_mul_left D hEL
    rw [Nat.mul_add, Nat.mul_comm D mxQ] at h1; exact h1
  have hsub_S : 0 < j * (dm - eps) - b2 := Nat.pos_of_ne_zero fun h => by
    rw [hS_eq, h, Nat.mul_zero] at hS_pos; omega
  have hb2_le_j : b2 ≤ j * (dm - eps) := by omega
  have hsub_lhs : 0 < j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * j * dm :=
    Nat.pos_of_ne_zero fun h => by rw [hlhs_eq, h, Nat.mul_zero] at hmx_lt; omega
  have h4b2_le : 4 * b2 * j * dm ≤ j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) := by omega
  have hL_alg : lhs0_num + s' * (4 * b2 * j * dm) + S_num * S_win + s' * (4 * b2 * S_win) =
      s' * (j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) + 4 * (j * (dm - eps)) * S_win) := by
    let P := j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps))
    have ha1 : lhs0_num + s' * (4 * b2 * j * dm) = s' * P := by
      rw [hlhs_eq, ← Nat.mul_add, Nat.sub_add_cancel h4b2_le]
    have ha2 : S_num * S_win + s' * (4 * b2 * S_win) = s' * (4 * (j * (dm - eps)) * S_win) := by
      rw [hS_eq]
      have hb1 : 4 * s' * (j * (dm - eps) - b2) * S_win = (4 * s' * S_win) * (j * (dm - eps) - b2) := by grind
      have hb2 : s' * (4 * b2 * S_win) = (4 * s' * S_win) * b2 := by grind
      have hb3 : s' * (4 * (j * (dm - eps)) * S_win) = (4 * s' * S_win) * (j * (dm - eps)) := by grind
      rw [hb1, hb2, hb3, ← Nat.mul_add, Nat.sub_add_cancel hb2_le_j]
    have hassoc : lhs0_num + s' * (4 * b2 * j * dm) + S_num * S_win + s' * (4 * b2 * S_win) =
        (lhs0_num + s' * (4 * b2 * j * dm)) + (S_num * S_win + s' * (4 * b2 * S_win)) := by grind
    rw [hassoc, ha1, ha2, ← Nat.mul_add]
  have hR_alg : s' * (4 * b2 * totalW + 4 * b2 * j * dm + 4 * b2 * S_win) =
      s' * (4 * b2 * totalW) + s' * (4 * b2 * j * dm) + s' * (4 * b2 * S_win) := by
    rw [Nat.mul_add, Nat.mul_add]
  have hB0_add : B0_num + mxQ * D = lhs0_num := by
    rw [hB0_eq]; exact Nat.sub_add_cancel (Nat.le_of_lt hmx_lt)
  omega

theorem hwin_to_abel_false
    (δ : Nat → Nat) (d j D S_num dt alpha B0_num U_gap : Nat)
    (hj1 : 1 ≤ j) (hanti : ∀ i, δ (i + 1) ≤ δ i) (hU : δ 0 ≤ U_gap)
    (hS_pos : 0 < S_num) (hB0_pos : 0 < B0_num) (htail : D * alpha ≤ S_num * j)
    (hbound : if 2 * S_num < 3 * D
      then U_gap * ((6 * D * D - 4 * D * S_num) * alpha * alpha + 4 * D * S_num * alpha * dt) <
           12 * S_num * (d + 1) * B0_num
      else U_gap * D * D * dt * alpha < 2 * S_num * (d + 1) * B0_num)
    (hwin_ex : ∀ a ≤ d, ∃ w_row : Nat → Nat,
      (∀ m, 1 ≤ m → m ≤ j →
        sumUpTo w_row m ≤ if m < 2 then 0 else min ((3 * m + dt) / 2) alpha) ∧
      B0_num + S_num * sumUpTo (fun i => δ (a + i)) j ≤
        D * sumUpTo (fun i => w_row i * δ (a + i)) j) :
    False := by
  let w_mat : Nat → Nat → Nat := fun a i =>
    if h : a ≤ d then (Classical.choose (hwin_ex a h)) i else 0
  have hpref : ∀ a ≤ d, ∀ m, 1 ≤ m → m ≤ j →
      sumUpTo (fun i => w_mat a i) m ≤ if m < 2 then 0 else min ((3 * m + dt) / 2) alpha := by
    intro a ha m hm1 hmj
    have hsum_eq : sumUpTo (fun i => w_mat a i) m = sumUpTo (Classical.choose (hwin_ex a ha)) m := by
      apply sumUpTo_congr; intro i _
      dsimp only [w_mat]; simp only [ha, ↓reduceDIte]
    rw [hsum_eq]
    exact (Classical.choose_spec (hwin_ex a ha)).1 m hm1 hmj
  have hwin : ∀ a ≤ d, B0_num + S_num * sumUpTo (fun i => δ (a + i)) j ≤
      D * sumUpTo (fun i => w_mat a i * δ (a + i)) j := by
    intro a ha
    have hsum_eq : sumUpTo (fun i => w_mat a i * δ (a + i)) j =
        sumUpTo (fun i => Classical.choose (hwin_ex a ha) i * δ (a + i)) j := by
      apply sumUpTo_congr; intro i _
      dsimp only [w_mat]; simp only [ha, ↓reduceDIte]
    rw [hsum_eq]
    exact (Classical.choose_spec (hwin_ex a ha)).2
  exact abel_uniform_sum_contradiction δ w_mat d j D S_num dt alpha B0_num U_gap
    hj1 hanti hU hS_pos hB0_pos htail hpref hwin hbound

theorem hwin_regimeA_alg (s' j dm w D S_num lhs0_num mxQ B0_num E_L totalW S_win sumW : Nat)
    (hw_jdm : w ≤ j * dm) (hmx_lt : mxQ * D < lhs0_num)
    (hD_eq : D = w * j * (j - 1))
    (hS_eq : S_num = s' * (2 * j * dm - w))
    (hlhs_eq : lhs0_num = s' * (j * j * dm * dm - w * j * dm))
    (hB0_eq : B0_num = lhs0_num - mxQ * D)
    (hcs : (j * dm + S_win) * (j * dm + S_win - w) ≤ w * totalW)
    (havg : s' * totalW ≤ j * (j - 1) * E_L)
    (hEL : E_L ≤ mxQ + sumW) :
    B0_num + S_num * S_win ≤ D * sumW := by
  have htang : j * dm * (j * dm - w) + (2 * j * dm - w) * S_win ≤ w * totalW := by
    have h2dm : w ≤ 2 * j * dm := by
      have : j * dm ≤ 2 * (j * dm) := Nat.le_mul_of_pos_left _ (by decide)
      have hc : 2 * (j * dm) = 2 * j * dm := (Nat.mul_assoc _ _ _).symm
      omega
    have h1 : j * dm * (j * dm - w) + (2 * j * dm - w) * S_win + S_win * S_win =
        (j * dm + S_win) * (j * dm + S_win - w) := by
      have h2 : (j * dm + S_win) - w = (j * dm - w) + S_win := by omega
      rw [h2]
      have hjw : (j * dm - w) + w = j * dm := Nat.sub_add_cancel hw_jdm
      have h2w : (2 * j * dm - w) + w = 2 * j * dm := Nat.sub_add_cancel h2dm
      grind
    omega
  have hmul_s' := Nat.mul_le_mul_left s' htang
  have hD_avg : s' * (w * totalW) ≤ D * E_L := by
    rw [hD_eq]
    have h1 : w * (s' * totalW) ≤ w * (j * (j - 1) * E_L) := Nat.mul_le_mul_left w havg
    have hx1 : s' * (w * totalW) = w * (s' * totalW) := by grind
    have hx2 : w * (j * (j - 1) * E_L) = w * j * (j - 1) * E_L := by grind
    omega
  have hDE_le : D * E_L ≤ mxQ * D + D * sumW := by
    have h1 := Nat.mul_le_mul_left D hEL
    rw [Nat.mul_add, Nat.mul_comm D mxQ] at h1; exact h1
  have hL_alg : s' * (j * dm * (j * dm - w) + (2 * j * dm - w) * S_win) = lhs0_num + S_num * S_win := by
    rw [hlhs_eq, hS_eq, Nat.mul_add]
    have hjw_sub : s' * (j * dm * (j * dm - w)) = s' * (j * j * dm * dm - w * j * dm) := by
      have heq : j * dm * (j * dm - w) = j * j * dm * dm - w * j * dm := by
        rw [Nat.mul_sub_left_distrib]; congr 1 <;> grind
      rw [heq]
    have hsw : s' * ((2 * j * dm - w) * S_win) = s' * (2 * j * dm - w) * S_win := by grind
    rw [hjw_sub, hsw]
  have hB0_add : B0_num + mxQ * D = lhs0_num := by
    rw [hB0_eq]; exact Nat.sub_add_cancel (Nat.le_of_lt hmx_lt)
  omega

theorem d_add_one_eq (M m_f q t j : Nat)
    (h1 : m_f + q = M) (h2 : j = t - m_f) (h3 : m_f < t) (h4 : t < M) :
    q - j + 1 = M - t + 1 := by
  omega

theorem w_eq_M_add_dm (p M t w dm : Nat) (hMp : M < p)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (hwlt : w < (M - t + 2) * dm) :
    w = M + dm ∧ (3 * M > p → dm < M) := by
  have hdm_pos : 1 ≤ dm := by
    by_cases h0 : dm = 0
    · rw [h0, Nat.mul_zero] at hwlt; omega
    · omega
  exact ⟨by omega, fun _ => by omega⟩

theorem core_embeds_main_branch {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (htf : R.IsTriangleFree)
    (hp_pos : 0 < p) (hℓ_pos : 0 < ℓ)
    (M t s Δ_t r w dm d0 st s' r' q j d : Nat)
    (I_rem W I_s : List (Fin p)) (H_rem S_in : List (Fin ℓ))
    (φ_free : List (Fin ℓ × Fin p)) (S_pairs : List (Nat × Nat))
    (hImax : ∀ J : List (Fin p), R.IsIndep J → J.length ≤ M)
    (hR_deg : ∀ x : Fin p, R.deg x ≤ M)
    (hW_nd : W.Nodup) (hW_len : W.length = w) (hw_eq : w = M + dm)
    (hufn_ge : ∀ x : Fin p, dm ≤ (W.filter fun y => !(R.adj x y)).length)
    (hIrem_lt : ∀ x ∈ I_rem, (W.filter fun y => !(R.adj x y)).length < ℓ)
    (hHrem_nd : H_rem.Nodup) (hHrem_len : H_rem.length = j) (hHrem_sub : ∀ v ∈ H_rem, v ∈ coreV3 H)
    (hSin_nd : S_in.Nodup) (hSin_len : S_in.length = s')
    (hSin_sub : ∀ u ∈ S_in, u ∈ coreS2 H ∧ s2Nbr1 H hℓ_pos u ∈ H_rem ∧ s2Nbr2 H hℓ_pos u ∈ H_rem)
    (hSpairs_eq : S_pairs = S_in.map fun u => (posIn H_rem (s2Nbr1 H hℓ_pos u), posIn H_rem (s2Nbr2 H hℓ_pos u)))
    (hSpairs_in : ∀ pr ∈ S_pairs, pr.1 < j ∧ pr.2 < j ∧ pr.1 ≠ pr.2)
    (hIs_nd : I_s.Nodup) (hIs_len : I_s.length = q)
    (hIs_pw : I_s.Pairwise (fun a b => (W.filter fun y => !(R.adj a y)).length ≥ (W.filter fun y => !(R.adj b y)).length))
    (hIs_sub : ∀ x ∈ I_s, x ∈ I_rem)
    (hMlt : M < ℓ) (hr_M : r + M = t + s) (hS_split : s' + st = s) (hr'_add : r' + st = r)
    (htM : t < M) (hj2 : 2 ≤ j) (hd02 : d0 + 2 ≤ r') (hr'_le_s' : r' ≤ s')
    (hqj_le : j ≤ q) (hd_eq : d = q - j) (hd1_eq : d + 1 = M - t + 1) (hq_pos : 0 < q)
    (hd0_iff : (3 * M ≤ p → d0 = p - 3 * M) ∧ (¬(3 * M ≤ p) → d0 = 0))
    (hd0_le_sub : 3 * M ≤ p → d0 ≤ dm - M) (hdm_lt_regB : 3 * M > p → dm < M)
    (hw_jdm : w ≤ j * dm) (hΔ_eq : Δ_t = coreDelta H)
    (m0 eps b2 D S_num lhs0_num Q0 α β Qa B0_num U_gap : Nat)
    (hm0_eq : m0 = (dm + 1) / 2) (heps_eq : eps = 2 * m0 - dm) (hb2_eq : b2 = M - eps)
    (hD_eq : D = if 3 * M > p then 4 * b2 * j * (j - 1) else w * j * (j - 1))
    (hS_eq : S_num = if 3 * M > p then 4 * s' * (j * (dm - eps) - b2) else s' * (2 * j * dm - w))
    (hlhs0_eq : lhs0_num = if 3 * M > p
      then s' * (j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * j * dm)
      else s' * (j * j * dm * dm - w * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hα_eq : α = r' - 1 - d0) (hβ_eq : β = (M - t + 1 + d0) * d0)
    (hQa_eq : Qa = α * dm + β) (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hU_eq : U_gap = ℓ - 1 - dm)
    (hS_pos : 0 < S_num) (htail : D * α ≤ S_num * j) (hmx_lt : max Q0 Qa * D < lhs0_num)
    (hbound : if 2 * S_num < 3 * D
      then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * Δ_t) < 12 * S_num * (M - t + 1) * B0_num
      else U_gap * D * D * Δ_t * α < 2 * S_num * (M - t + 1) * B0_num)
    (hCombine : ∀ φ_rem : List (Fin ℓ × Fin p),
      φ_rem.length = H_rem.length → (φ_rem.map Prod.fst).Nodup → (φ_rem.map Prod.snd).Nodup →
      (∀ q ∈ φ_rem, q.1 ∈ H_rem ∧ q.2 ∈ I_rem) → ((φ_free ++ φ_rem).map Prod.fst).Nodup)
    (hFinish_Min : ∀ φ_rem Mat_in : List (Fin ℓ × Fin p),
      φ_rem.length = H_rem.length → (φ_rem.map Prod.fst).Nodup → (φ_rem.map Prod.snd).Nodup →
      (∀ q ∈ φ_rem, q.1 ∈ H_rem ∧ q.2 ∈ I_rem) →
      Mat_in.length = r' → (Mat_in.map Prod.fst).Nodup → (Mat_in.map Prod.snd).Nodup →
      (∀ q ∈ Mat_in, q.1 ∈ S_in ∧ q.2 ∈ W ∧
        !(R.adj (lookupPair ⟨0, hp_pos⟩ (φ_free ++ φ_rem) (s2Nbr1 H hℓ_pos q.1)) q.2) &&
        !(R.adj (lookupPair ⟨0, hp_pos⟩ (φ_free ++ φ_rem) (s2Nbr2 H hℓ_pos q.1)) q.2) = true) →
      H.EmbedsInCompl R) :
    H.EmbedsInCompl R := by
  let dP : Fin p := ⟨0, hp_pos⟩
  let dℓ : Fin ℓ := ⟨0, hℓ_pos⟩
  let ufn : Fin p → Nat := fun x => (W.filter fun y => !(R.adj x y)).length
  let wfn : Fin p → Fin p → Nat := fun a b => (W.filter fun y => !(R.adj a y) && !(R.adj b y)).length
  let δ : Nat → Nat := fun i => if i < q then ufn (I_s.getD i dP) - dm else 0
  have hWin_props : ∀ a, a ≤ d →
      let W_a := (I_s.drop a).take j
      W_a.length = j ∧ W_a.Nodup ∧ (∀ x ∈ W_a, x ∈ I_rem) ∧
      (∀ x ∈ W_a, dm ≤ ufn x ∧ ufn x ≤ ufn (I_s.getD a dP)) := by
    intro a ha W_a
    have ha_lt : a < I_s.length := by rw [hIs_len]; omega
    have hWa_len : W_a.length = j := List.length_take_of_le (by rw [List.length_drop, hIs_len]; omega)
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
  have hanti : ∀ i, δ (i + 1) ≤ δ i := by
    intro i
    by_cases hi1 : i + 1 < q
    · have hi : i < q := by omega
      have hi_lt : i < I_s.length := by rw [hIs_len]; exact hi
      have hpw_drop : (I_s.drop i).Pairwise (fun x y => ufn x ≥ ufn y) := by
        have : (I_s.take i ++ I_s.drop i).Pairwise (fun x y => ufn x ≥ ufn y) := by
          rw [List.take_append_drop]; exact hIs_pw
        exact (List.pairwise_append.mp this).2.1
      have hdrop_eq := drop_eq_getD_cons dP I_s i hi_lt
      rw [hdrop_eq] at hpw_drop
      have hpw_head := (List.pairwise_cons.mp hpw_drop).1
      have hmem1 : I_s.getD (i + 1) dP ∈ I_s.drop (i + 1) := by
        have hi1_lt : i + 1 < I_s.length := by rw [hIs_len]; exact hi1
        rw [drop_eq_getD_cons dP I_s (i + 1) hi1_lt]
        exact List.mem_cons_self
      have hle : ufn (I_s.getD (i + 1) dP) ≤ ufn (I_s.getD i dP) := hpw_head _ hmem1
      dsimp only [δ]; simp only [hi1, hi, ↓reduceIte]; omega
    · dsimp only [δ]; simp only [hi1, ↓reduceIte]; exact Nat.zero_le _
  have hU_bd : δ 0 ≤ U_gap := by
    have h0_lt : 0 < I_s.length := by rw [hIs_len]; exact hq_pos
    have hmem : I_s.getD 0 dP ∈ I_rem := by
      rw [getD_eq_listAt dP I_s 0 h0_lt]; exact hIs_sub _ (listAt_mem dP I_s 0 h0_lt)
    have hlt := hIrem_lt _ hmem
    rw [hU_eq]; dsimp only [δ, ufn]; simp only [hq_pos, ↓reduceIte]; omega
  by_cases h_match_ok : ∃ a : Nat, a ≤ d ∧
      (let W_a := (I_s.drop a).take j
       ∃ L ∈ kTuples W_a j,
         let φ_rem := H_rem.map fun v => (v, L.getD (posIn H_rem v) dP)
         let φV3 := φ_free ++ φ_rem
         let E : Fin ℓ → Fin p → Bool := fun u y =>
           !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
           !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
         ∃ Mat : List (Fin ℓ × Fin p), Mat.length ≥ r' ∧
           (Mat.map Prod.fst).Nodup ∧ (Mat.map Prod.snd).Nodup ∧
           (∀ pr ∈ Mat, pr.1 ∈ S_in ∧ pr.2 ∈ W ∧ E pr.1 pr.2 = true))
  · rcases h_match_ok with ⟨a, ha, L, hL_mem, Mat_raw, hMat_ge, hMat1_r, hMat2_r, hMatmem_r⟩
    have hWap := hWin_props a ha
    let W_a := (I_s.drop a).take j
    have hL_props := mem_kTuples_props j W_a hWap.2.1 L hL_mem
    rcases tuple_pairs_props H_rem I_rem L dℓ dP hHrem_nd hHrem_len hL_props.1 hL_props.2.1
        (fun x hx => hWap.2.2.1 x (hL_props.2.2 x hx)) with
      ⟨hr_l, hr1, hr2, hr_m, _hr_cov⟩
    let φ_rem := H_rem.map fun v => (v, L.getD (posIn H_rem v) dP)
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
  · exfalso
    have hwin_ex : ∀ a ≤ d, ∃ w_row : Nat → Nat,
        (∀ m, 1 ≤ m → m ≤ j →
          sumUpTo w_row m ≤ if m < 2 then 0 else min ((3 * m + Δ_t) / 2) α) ∧
        B0_num + S_num * sumUpTo (fun i => δ (a + i)) j ≤
          D * sumUpTo (fun i => w_row i * δ (a + i)) j := by
      intro a ha
      have hWap := hWin_props a ha
      let W_a := (I_s.drop a).take j
      rcases exists_kTuple_pair_sum_ge j j hj2 (Nat.le_refl j) W_a hWap.2.1 hWap.1
          S_pairs hSpairs_in wfn dP with ⟨L, hL_mem, hL_avg⟩
      have hL_props := mem_kTuples_props j W_a hWap.2.1 L hL_mem
      rcases tuple_pairs_props H_rem I_rem L dℓ dP hHrem_nd hHrem_len hL_props.1 hL_props.2.1
          (fun x hx => hWap.2.2.1 x (hL_props.2.2 x hx)) with
        ⟨_hr_l, _hr1, _hr2, _hr_m, hr_cov⟩
      let φ_rem := H_rem.map fun v => (v, L.getD (posIn H_rem v) dP)
      let φV3 := φ_free ++ φ_rem
      have hV3_1'' : (φV3.map Prod.fst).Nodup := hCombine φ_rem _hr_l _hr1 _hr2 _hr_m
      let E : Fin ℓ → Fin p → Bool := fun u y =>
        !(R.adj (lookupPair dP φV3 (s2Nbr1 H hℓ_pos u)) y) &&
        !(R.adj (lookupPair dP φV3 (s2Nbr2 H hℓ_pos u)) y)
      have hlookup_Sin : ∀ u ∈ S_in,
          lookupPair dP φV3 (s2Nbr1 H hℓ_pos u) = L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∧
          lookupPair dP φV3 (s2Nbr2 H hℓ_pos u) = L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∧
          L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∈ W_a ∧
          L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∈ W_a := by
        intro u hu
        have hboth := (hSin_sub u hu).2
        have hl1 := lookupPair_mem_snd dP φV3 hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth.1))
        have hl2 := lookupPair_mem_snd dP φV3 hV3_1'' _ (List.mem_append_right _ (hr_cov _ hboth.2))
        have hp1 : posIn H_rem (s2Nbr1 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.1
        have hp2 : posIn H_rem (s2Nbr2 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.2
        have hm1 : L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP ∈ W_a := by
          rw [getD_eq_listAt dP L _ hp1]; exact hL_props.2.2 _ (listAt_mem dP L _ hp1)
        have hm2 : L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP ∈ W_a := by
          rw [getD_eq_listAt dP L _ hp2]; exact hL_props.2.2 _ (listAt_mem dP L _ hp2)
        exact ⟨hl1, hl2, hm1, hm2⟩
      let idxV : Fin ℓ → Nat := fun v => posIn W_a (L.getD (posIn H_rem v) dP)
      let i_max : Fin ℓ → Nat := fun u => max (idxV (s2Nbr1 H hℓ_pos u)) (idxV (s2Nbr2 H hℓ_pos u))
      let δu : Fin ℓ → Nat := fun u => δ (a + i_max u)
      have himax_lt : ∀ u ∈ S_in, i_max u < j := by
        intro u hu
        have hl := hlookup_Sin u hu
        have h1 : idxV (s2Nbr1 H hℓ_pos u) < j := by
          dsimp only [idxV]; rw [← hWap.1]; exact posIn_lt W_a _ hl.2.2.1
        have h2 : idxV (s2Nbr2 H hℓ_pos u) < j := by
          dsimp only [idxV]; rw [← hWap.1]; exact posIn_lt W_a _ hl.2.2.2
        dsimp only [i_max]; omega
      have hdegMin : ∀ u ∈ S_in, d0 ≤ (W.filter fun y => E u y).length := by
        intro u hu
        by_cases hd0_pos : 3 * M ≤ p
        · have hl := hlookup_Sin u hu
          let x1 := L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP
          let x2 := L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP
          have hge := pair_deg_ge_of_adj R W hW_nd x1 x2 M dm (hufn_ge x1) (hR_deg x2)
          have heq : (W.filter fun y => E u y).length =
              (W.filter fun y => !(R.adj x1 y) && !(R.adj x2 y)).length :=
            filter_length_congr W _ _ (fun y _ => by dsimp only [E]; rw [hl.1, hl.2.1])
          rw [heq]
          exact Nat.le_trans (hd0_le_sub hd0_pos) hge
        · have : d0 = 0 := hd0_iff.2 hd0_pos
          rw [this]; exact Nat.zero_le _
      have hdegMax : ∀ u ∈ S_in, (W.filter fun y => E u y).length ≤ dm + δu u := by
        intro u hu
        have hl := hlookup_Sin u hu
        have hi_lt : i_max u < j := himax_lt u hu
        have hδu_eq : dm + δu u = ufn (W_a.getD (i_max u) dP) := by
          have hget1 : W_a.getD (i_max u) dP = I_s.getD (a + i_max u) dP := by
            dsimp only [W_a]
            rw [getD_take_lt dP (I_s.drop a) j (i_max u) hi_lt, getD_drop_eq dP I_s a (i_max u)]
          have hge_dm : dm ≤ ufn (I_s.getD (a + i_max u) dP) := hufn_ge _
          have hlt_q : a + i_max u < q := by omega
          dsimp only [δu, δ]; simp only [hlt_q, ↓reduceIte]
          rw [hget1]; omega
        rw [hδu_eq]
        let i1 := idxV (s2Nbr1 H hℓ_pos u)
        let i2 := idxV (s2Nbr2 H hℓ_pos u)
        have hW_get_pos : ∀ (x : Fin p), x ∈ W_a → W_a.getD (posIn W_a x) dP = x := by
          intro x hx
          have hpl := posIn_lt W_a x hx
          rw [getD_eq_listAt dP W_a _ hpl, listAt_posIn dP W_a x hx]
        by_cases hmx1 : i2 ≤ i1
        · have hEq : W_a.getD (i_max u) dP = L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP := by
            dsimp only [i_max]; rw [Nat.max_eq_left hmx1]; exact hW_get_pos _ hl.2.2.1
          rw [hEq]
          exact filter_length_le_of_imp W _ _ (fun y _ hy => by
            dsimp only [E] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
            rw [hl.1] at hy; rw [hy.1]; rfl)
        · have hEq : W_a.getD (i_max u) dP = L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP := by
            dsimp only [i_max]; rw [Nat.max_eq_right (Nat.le_of_not_ge hmx1)]; exact hW_get_pos _ hl.2.2.2
          rw [hEq]
          exact filter_length_le_of_imp W _ _ (fun y _ hy => by
            dsimp only [E] at hy; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
            rw [hl.2.1] at hy; rw [hy.2]; rfl)
      rcases bipartite_matching_of_prefix_spread_konig E S_in W r' d0 dm δu
          hSin_nd hW_nd (hSin_len ▸ hr'_le_s') (by omega) hdegMin hdegMax with
        ⟨Mat, hMat_ge, hMat_1, hMat_2, hMat_mem⟩ | ⟨C, hC_nd, hC_sub, hC_len, hC_sum⟩
      · exact False.elim (h_match_ok ⟨a, ha, L, hL_mem, Mat, hMat_ge, hMat_1, hMat_2, hMat_mem⟩)
      · let w_row : Nat → Nat := fun i => (C.filter fun u => decide (i_max u = i)).length
        refine ⟨w_row, ?_, ?_⟩
        · intro m hm1 hmj
          rw [sumUpTo_bucket_count C i_max m]
          let A := C.filter fun u => decide (i_max u < m)
          by_cases hm2 : m < 2
          · have hm_eq1 : m = 1 := by omega
            have hA_nil : A = [] := by
              by_cases hne : A = []
              · exact hne
              · rcases List.exists_mem_of_ne_nil A hne with ⟨u, hu⟩
                have hu' := List.mem_filter.mp hu
                have huSin := hC_sub u hu'.1
                have hboth := (hSin_sub u huSin).2
                have hnbr := s2Nbr_props H hmc hℓ_pos u (hSin_sub u huSin).1
                have him0 : i_max u = 0 := by have := hu'.2; simp only [decide_eq_true_eq] at this; omega
                have hi1 : idxV (s2Nbr1 H hℓ_pos u) = 0 := by dsimp only [i_max] at him0; omega
                have hi2 : idxV (s2Nbr2 H hℓ_pos u) = 0 := by dsimp only [i_max] at him0; omega
                have hl := hlookup_Sin u huSin
                have hW_get_pos : ∀ (x : Fin p), x ∈ W_a → W_a.getD (posIn W_a x) dP = x := fun x hx => by
                  rw [getD_eq_listAt dP W_a _ (posIn_lt W_a x hx), listAt_posIn dP W_a x hx]
                have hLx : L.getD (posIn H_rem (s2Nbr1 H hℓ_pos u)) dP = L.getD (posIn H_rem (s2Nbr2 H hℓ_pos u)) dP := by
                  rw [← hW_get_pos _ hl.2.2.1, ← hW_get_pos _ hl.2.2.2]
                  dsimp only [idxV] at hi1 hi2; rw [hi1, hi2]
                have hp1 : posIn H_rem (s2Nbr1 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.1
                have hp2 : posIn H_rem (s2Nbr2 H hℓ_pos u) < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hboth.2
                rw [getD_eq_listAt dP L _ hp1, getD_eq_listAt dP L _ hp2] at hLx
                have hpeq := listAt_inj dP L hL_props.2.1 _ _ hp1 hp2 hLx
                have hv1 := listAt_posIn dℓ H_rem _ hboth.1
                have hv2 := listAt_posIn dℓ H_rem _ hboth.2
                rw [hpeq] at hv1
                exact False.elim (hnbr.2.2.1 (hv1.symm.trans hv2))
            simp only [hm2, ↓reduceIte]; change A.length ≤ 0; rw [hA_nil]; simp
          · simp only [hm2, ↓reduceIte]
            have hA_le_C : A.length ≤ C.length := by
              dsimp only [A]; exact length_le_of_nodup_subset _ _ (hC_nd.filter _) (fun _ hx => (List.mem_filter.mp hx).1)
            have hA_le_α : A.length ≤ α := by rw [hα_eq]; exact Nat.le_trans hA_le_C hC_len
            let T := H_rem.filter fun v => decide (idxV v < m)
            have hT_nd : T.Nodup := hHrem_nd.filter _
            have hA_nd : A.Nodup := hC_nd.filter _
            have hA_sub : ∀ u ∈ A, u ∈ coreS2 H := fun u hu =>
              (hSin_sub u (hC_sub u (List.mem_filter.mp hu).1)).1
            have hT_sub : ∀ v ∈ T, v ∈ coreV3 H := fun v hv =>
              hHrem_sub v (List.mem_filter.mp hv).1
            have hboth_T : ∀ u ∈ A, s2Nbr1 H hℓ_pos u ∈ T ∧ s2Nbr2 H hℓ_pos u ∈ T := by
              intro u hu
              have hu' := List.mem_filter.mp hu
              have huSin := hC_sub u hu'.1
              have hb := (hSin_sub u huSin).2
              have him : i_max u < m := by have := hu'.2; simp only [decide_eq_true_eq] at this; exact this
              have hi1 : idxV (s2Nbr1 H hℓ_pos u) < m := by dsimp only [i_max] at him; omega
              have hi2 : idxV (s2Nbr2 H hℓ_pos u) < m := by dsimp only [i_max] at him; omega
              exact ⟨List.mem_filter.mpr ⟨hb.1, by simp [hi1]⟩, List.mem_filter.mpr ⟨hb.2, by simp [hi2]⟩⟩
            have hcs_core := s2_subset_bound_of_minCore H hmc hℓ_pos A T hA_nd hT_nd hA_sub hT_sub hboth_T
            have hT_le_m : T.length ≤ m := by
              have hinj : ∀ v1 ∈ T, ∀ v2 ∈ T, idxV v1 = idxV v2 → v1 = v2 := by
                intro v1 hv1 v2 hv2 heq
                have hv1' := (List.mem_filter.mp hv1).1
                have hv2' := (List.mem_filter.mp hv2).1
                have hp1 : posIn H_rem v1 < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hv1'
                have hp2 : posIn H_rem v2 < L.length := by rw [hL_props.1, ← hHrem_len]; exact posIn_lt H_rem _ hv2'
                have hx1 : L.getD (posIn H_rem v1) dP ∈ W_a := by
                  rw [getD_eq_listAt dP L _ hp1]; exact hL_props.2.2 _ (listAt_mem dP L _ hp1)
                have hx2 : L.getD (posIn H_rem v2) dP ∈ W_a := by
                  rw [getD_eq_listAt dP L _ hp2]; exact hL_props.2.2 _ (listAt_mem dP L _ hp2)
                have hLx : L.getD (posIn H_rem v1) dP = L.getD (posIn H_rem v2) dP := by
                  rw [← listAt_posIn dP W_a _ hx1, ← listAt_posIn dP W_a _ hx2]
                  dsimp only [idxV] at heq; rw [heq]
                rw [getD_eq_listAt dP L _ hp1, getD_eq_listAt dP L _ hp2] at hLx
                have hpeq := listAt_inj dP L hL_props.2.1 _ _ hp1 hp2 hLx
                have h1 := listAt_posIn dℓ H_rem v1 hv1'
                have h2 := listAt_posIn dℓ H_rem v2 hv2'
                rw [hpeq] at h1; exact h1.symm.trans h2
              have hmap_nd : (T.map idxV).Nodup := map_nodup_of_injOn idxV T hT_nd hinj
              have hmap_sub : ∀ x ∈ T.map idxV, x ∈ List.range m := by
                intro x hx
                rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
                have hlt := (List.mem_filter.mp hv).2
                simp only [decide_eq_true_eq] at hlt
                exact List.mem_range.mpr hlt
              have hle := length_le_of_nodup_subset (T.map idxV) (List.range m) hmap_nd hmap_sub
              rw [List.length_map, List.length_range] at hle
              exact hle
            have hA_le_div : A.length ≤ (3 * m + Δ_t) / 2 := by rw [hΔ_eq]; omega
            change A.length ≤ min ((3 * m + Δ_t) / 2) α
            exact Nat.le_min.mpr ⟨hA_le_div, hA_le_α⟩
        · let E_L := (S_pairs.map fun pr => wfn (L.getD pr.1 dP) (L.getD pr.2 dP)).sum
          let totalW := (W_a.map fun x => ((W_a.erase x).map fun b => wfn x b).sum).sum
          let S_win := sumUpTo (fun i => δ (a + i)) j
          have hE_sum : (S_in.map fun u => (W.filter fun y => E u y).length).sum = E_L := by
            dsimp only [E_L]; rw [hSpairs_eq, List.map_map]
            congr 1; apply List.map_congr_left; intro u hu
            have hl := hlookup_Sin u hu
            exact filter_length_congr W _ _ (fun y _ => by dsimp only [E]; rw [hl.1, hl.2.1])
          have hw_sum_eq : sumUpTo (fun i => w_row i * δ (a + i)) j = (C.map δu).sum := by
            dsimp only [w_row, δu]
            exact sumUpTo_bucket_weight C i_max (fun i => δ (a + i)) j (fun u hu => himax_lt u (hC_sub u hu))
          have hβ_eq : (s' - (r' - 1 - d0)) * d0 = β := by
            rw [hβ_eq]; exact beta_factor_eq s st t M r r' s' d0 hS_split hr_M hr'_add hd02 htM
          have hEL_ub : E_L ≤ max Q0 Qa + sumUpTo (fun i => w_row i * δ (a + i)) j := by
            rw [← hE_sum, hw_sum_eq]
            rw [hSin_len] at hC_sum
            have hm_q : max (s' * (r' - 1)) ((r' - 1 - d0) * dm + (s' - (r' - 1 - d0)) * d0) = max Q0 Qa := by
              rw [hQ0_eq, hQa_eq, hα_eq, hβ_eq]
            rw [hm_q] at hC_sum
            exact hC_sum
          have ha_j_q : a + j ≤ q := Nat.add_le_of_le_sub hqj_le (hd_eq ▸ ha)
          have hS_sum_eq : (W_a.map fun x => (W.filter fun y => !(R.adj x y)).length).sum = j * dm + S_win := by
            have hm1 := take_drop_map_eq_range dP ufn j I_s a (by rw [hIs_len]; exact ha_j_q)
            have hm2 : (List.range j).map (fun i => ufn (I_s.getD (a + i) dP)) =
                (List.range j).map (fun i => dm + δ (a + i)) := by
              apply List.map_congr_left; intro i hi
              have hi_lt : i < j := List.mem_range.mp hi
              have hlt_q : a + i < q := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt a) ha_j_q
              have hge := hufn_ge (I_s.getD (a + i) dP)
              dsimp only [δ, ufn]; simp only [hlt_q, ↓reduceIte]; omega
            have hS_win_range : S_win = ((List.range j).map fun i => δ (a + i)).sum :=
              sumUpTo_eq_list_range (fun i => δ (a + i)) j
            change (W_a.map ufn).sum = j * dm + S_win
            dsimp only [W_a]
            rw [hm1, hm2, sum_map_add, sum_map_const, List.length_range, hS_win_range]
          have havg_a : s' * totalW ≤ j * (j - 1) * E_L := by
            have hlen : S_pairs.length = s' := by rw [hSpairs_eq, List.length_map, hSin_len]
            rw [hlen] at hL_avg; exact hL_avg
          by_cases hRegB : 3 * M > p
          · have hdm_pos : 1 ≤ dm := by
              by_cases hdm0 : dm = 0
              · exfalso
                have heps0 : eps = 0 := by rw [heps_eq, hm0_eq, hdm0]
                rw [hS_eq] at hS_pos; simp only [hRegB, ↓reduceIte] at hS_pos; rw [hdm0, heps0] at hS_pos
                have hzero : 4 * s' * (j * (0 - 0) - b2) = 0 := by simp
                rw [hzero] at hS_pos
                exact Nat.lt_irrefl 0 hS_pos
              · omega
            have hms := matching_split_totalW_linear_bound R htf M dm j S_win hImax
              W W_a hW_nd (by rw [hW_len, hw_eq]) hWap.1 (hdm_lt_regB hRegB) hdm_pos hS_sum_eq
            dsimp only at hms
            rw [← hm0_eq, ← heps_eq, ← hb2_eq] at hms
            exact hwin_regimeB_alg s' j dm eps b2 D S_num lhs0_num (max Q0 Qa) B0_num E_L totalW S_win
              (sumUpTo (fun i => w_row i * δ (a + i)) j) hS_pos hmx_lt
              (by rw [hD_eq]; simp only [hRegB, ↓reduceIte]) (by rw [hS_eq]; simp only [hRegB, ↓reduceIte])
              (by rw [hlhs0_eq]; simp only [hRegB, ↓reduceIte]) hB0_eq hms havg_a hEL_ub
          · have hcs := cauchy_schwarz_wfn_total_sum R W W_a (by
              change W.length ≤ (W_a.map fun x => (W.filter fun y => !(R.adj x y)).length).sum
              rw [hW_len, hS_sum_eq]; omega)
            rw [hW_len] at hcs
            change (W_a.map fun x => (W.filter fun y => !(R.adj x y)).length).sum *
                ((W_a.map fun x => (W.filter fun y => !(R.adj x y)).length).sum - w) ≤ w * totalW at hcs
            rw [hS_sum_eq] at hcs
            exact hwin_regimeA_alg s' j dm w D S_num lhs0_num (max Q0 Qa) B0_num E_L totalW S_win
              (sumUpTo (fun i => w_row i * δ (a + i)) j) hw_jdm hmx_lt
              (by rw [hD_eq]; simp only [hRegB, ↓reduceIte]) (by rw [hS_eq]; simp only [hRegB, ↓reduceIte])
              (by rw [hlhs0_eq]; simp only [hRegB, ↓reduceIte]) hB0_eq hcs havg_a hEL_ub
    have hB0_pos : 0 < B0_num := by rw [hB0_eq]; exact Nat.sub_pos_of_lt hmx_lt
    rw [← hd1_eq] at hbound
    exact hwin_to_abel_false δ d j D S_num Δ_t α B0_num U_gap
      (by omega) hanti hU_bd hS_pos hB0_pos htail hbound hwin_ex

theorem core_embeds_of_43k_le_4p {ℓ k p : Nat} (H : SimpleGraph ℓ) (R : SimpleGraph p)
    (hmc : H.IsMinCore k) (htf : R.IsTriangleFree) (hp : 43 * k ≤ 4 * p) :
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
      have hMp_lt : I.length < p := by omega
      let dP : Fin p := ⟨0, hp_pos⟩
      let dℓ : Fin ℓ := ⟨0, hℓ_pos⟩
      let M := I.length
      let r := ℓ - M
      let w := p - M
      let dm := p - 2 * M
      let d0 := if 3 * M ≤ p then p - 3 * M else 0
      have h2M_gt : p - ℓ < 2 * M := by dsimp only [M]; omega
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
      by_cases h3_free : t - 1 ≤ m_f
      · exact embed_core_subcase_3_1 H R hmc I W I_free I_rem hI hp_pos hℓ_pos hMlt hW_nd hW_nI hR_deg
          hS₂_nd hV₃_nd hts htM hIfree_nd hIrem_nd hI_split hIfree_prop hIrem_prop h3_free
      · have hm_f_lt : m_f < t - 1 := by omega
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
        · rcases fin_inject_of_card_le H_rem I_rem hHrem_nd hIrem_nd (by omega) with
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
        · have hst_lt : st < r := by omega
          rcases case3_43_4_bounds k p Δ_t e₃ t s ℓ M w dm d0 r st j hmc.2.1 hp ht_dt ht2
              hs_dt_e3 hts.symm h2M_gt hMlt rfl rfl rfl rfl hst_lt h_tst hj2 hjt with
            ⟨htM', _hrs', hdm_ℓ, _hMt_pos, hw_q1, hcore_b⟩
          let r' := r - st
          have hr'_ge1 : 1 ≤ r' := by dsimp only [r']; omega
          have hr'_le_s' : r' ≤ s' := by dsimp only [r', s', st]; omega
          have hr'_add : r' + st = r := by dsimp only [r']; omega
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
          · have h3M : 3 * M ≤ p := by dsimp only [d0] at hr'_le_d0; split at hr'_le_d0 <;> omega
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
              dsimp only [ufn] at hu1
              have hd0_eq' : d0 = p - 3 * M := by dsimp only [d0]; simp [h3M]
              dsimp only [dm] at hu1; dsimp only [r'] at hr'_le_d0; omega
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
            · have hq_ge : M - t + 2 ≤ q := by dsimp only [q]; omega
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
            · have hr'2 : 2 ≤ r' := by omega
              rcases hcore_b hd0_lt_r' with ⟨hBr1_pack, hBr2_pack⟩
              let I_s := sortDesc ufn I_rem
              have hIs_nd : I_s.Nodup := nodup_sortDesc ufn hIrem_nd
              have hIs_len : I_s.length = q := length_sortDesc ufn I_rem
              have hIs_pw : I_s.Pairwise (fun a b => ufn a ≥ ufn b) := sortDesc_pairwise ufn I_rem
              have hIs_sub : ∀ x ∈ I_s, x ∈ I_rem := fun x hx => (mem_sortDesc ufn x I_rem).mp hx
              let d := q - j
              have hqj_le : j ≤ q := by
                clear hW_len hW_nI hR_deg hIfree_prop hIrem_prop
                dsimp only [q, j]; omega
              have hWin_props : ∀ a, a ≤ d →
                  let W_a := (I_s.drop a).take j
                  W_a.length = j ∧ W_a.Nodup ∧ (∀ x ∈ W_a, x ∈ I_rem) ∧
                  (∀ x ∈ W_a, dm ≤ ufn x ∧ ufn x ≤ ufn (I_s.getD a dP)) := by
                intro a ha W_a
                have ha_lt : a < I_s.length := by rw [hIs_len]; omega
                have hWa_len : W_a.length = j := List.length_take_of_le (by rw [List.length_drop, hIs_len]; omega)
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
              · have h3M : 3 * M ≤ p := by dsimp only [d0] at hd0_eq_r'1; split at hd0_eq_r'1 <;> omega
                have hd0_eq : d0 = p - 3 * M := by dsimp only [d0]; simp [h3M]
                rcases hBr1_pack hr'2 with ⟨_hD_pos, hQ0_lt, hw_jdm⟩
                have hs'eq : s - st = s' := by
                  clear hW_len hW_nI hR_deg hIfree_prop hIrem_prop hWin_props
                  dsimp only [s', st]; omega
                rw [hs'eq] at hQ0_lt
                have hB1 : w * (j - 1) * (r' - 1) + dm * w < j * dm * dm := by
                  have hs'_pos : 0 < s' := by dsimp only [s'] at hr'_le_s' ⊢; omega
                  have hcancel : (r' - 1) * (w * j * (j - 1)) < j * j * dm * dm - w * j * dm :=
                    Nat.lt_of_mul_lt_mul_left (a := s') (by
                      have h1 : s' * ((r' - 1) * (w * j * (j - 1))) = s' * (r' - 1) * (w * j * (j - 1)) := by grind
                      have h2 := hQ0_lt
                      simp only [Nat.not_lt_of_ge h3M, ↓reduceIte] at h2
                      grind)
                  have hmul_j : j * (w * (j - 1) * (r' - 1) + dm * w) < j * (j * dm * dm) := by
                    have hdm_w : w * dm ≤ j * dm * dm := by
                      calc w * dm ≤ (j * dm) * dm := Nat.mul_le_mul_right dm hw_jdm
                        _ = j * dm * dm := by grind
                    have ha : j * (w * (j - 1) * (r' - 1) + dm * w) = (r' - 1) * (w * j * (j - 1)) + w * j * dm := by grind
                    have hb : j * (j * dm * dm) = j * j * dm * dm := by grind
                    omega
                  exact Nat.lt_of_mul_lt_mul_left hmul_j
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
                  exact filter_length_congr W _ _ (fun y _ => by dsimp only [E]; rw [hl.1, hl.2.1])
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
              · -- Main Case (`d0 + 2 ≤ r'`): Prefix-Spread König + Uniform Abel Sum Contradiction!
                have hd02 : d0 + 2 ≤ r' := by omega
                rcases hBr1_pack hr'2 with ⟨_hD_pos, _hQ0_lt, hw_jdm⟩
                rcases hBr2_pack hd02 with ⟨hS_pos, htail, hmx_lt, _hw_jdm2, hbound⟩
                have hs'eq : s - st = s' := by
                  clear hW_len hW_nI hR_deg hIfree_prop hIrem_prop hWin_props
                  dsimp only [s', st]; omega
                rw [hs'eq] at hS_pos htail hmx_lt hbound
                have hSin_len' : S_in.length = s' := rfl
                have hSin_sub' : ∀ u ∈ S_in, u ∈ coreS2 H ∧ s2Nbr1 H hℓ_pos u ∈ H_rem ∧ s2Nbr2 H hℓ_pos u ∈ H_rem := by
                  intro u hu
                  have hu' := List.mem_filter.mp hu
                  have hboth := hu'.2
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
                  exact ⟨hu'.1, hboth.1, hboth.2⟩
                have hhr_M : r + M = t + s := by
                  have hM_le_ℓ : M ≤ ℓ := Nat.le_of_lt hMlt
                  calc r + M = ℓ := Nat.sub_add_cancel hM_le_ℓ
                    _ = t + s := hts.symm
                have hd0_iff' : (3 * M ≤ p → d0 = p - 3 * M) ∧ (¬(3 * M ≤ p) → d0 = 0) :=
                  ⟨fun h => by dsimp only [d0]; simp [h], fun h => by dsimp only [d0]; simp [h]⟩
                have hd0_le' : 3 * M ≤ p → d0 ≤ dm - M := fun h3M =>
                  d0_le_dm_sub_M p M d0 dm (hd0_iff'.1 h3M) rfl
                have hd1_eq : d + 1 = M - t + 1 :=
                  d_add_one_eq M m_f q t j hI_split rfl (Nat.lt_of_lt_of_le hm_f_lt (Nat.sub_le t 1)) htM
                have hq_pos : 0 < q :=
                  Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hj2 hqj_le)
                have ⟨hw_dm_M, hdm_lt_M⟩ := w_eq_M_add_dm p M t w dm hMp_lt rfl rfl hw_q1
                let m0v := (dm + 1) / 2
                let epsv := 2 * m0v - dm
                let b2v := M - epsv
                let Dv := if 3 * M > p then 4 * b2v * j * (j - 1) else w * j * (j - 1)
                let S_numv := if 3 * M > p then 4 * s' * (j * (dm - epsv) - b2v) else s' * (2 * j * dm - w)
                let lhs0v := if 3 * M > p
                  then s' * (j * j * (b2v * (dm + epsv) + (dm - epsv) * (dm - epsv)) - 4 * b2v * j * dm)
                  else s' * (j * j * dm * dm - w * j * dm)
                let Q0v := s' * (r' - 1)
                let αv := r' - 1 - d0
                let βv := (M - t + 1 + d0) * d0
                let Qav := αv * dm + βv
                let B0v := lhs0v - max Q0v Qav * Dv
                let U_gapv := ℓ - 1 - dm
                exact core_embeds_main_branch H R hmc htf hp_pos hℓ_pos
                  M t s Δ_t r w dm d0 st s' r' q j d
                  I_rem W I_s H_rem S_in φ_free S_pairs
                  hImax hR_deg hW_nd hW_len hw_dm_M hufn_ge
                  (fun x hx => (hIrem_prop x hx).2)
                  hHrem_nd hHrem_len hHrem_sub hSin_nd hSin_len' hSin_sub' rfl hSpairs_in
                  hIs_nd hIs_len hIs_pw hIs_sub hMlt hhr_M hS_split hr'_add htM hj2 hd02 hr'_le_s'
                  hqj_le rfl hd1_eq hq_pos hd0_iff' hd0_le' hdm_lt_M hw_jdm rfl
                  m0v epsv b2v Dv S_numv lhs0v Q0v αv βv Qav B0v U_gapv
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  hS_pos htail hmx_lt hbound
                  (fun φ_rem hl h1 h2 hm => (hCombine_φ φ_free φ_rem hf_l hf1 hf2 hf_m hl h1 h2 hm).2.1)
                  hFinish_Min

/-! ## Section 7: Main Lower Bound Theorems for Erdős #1182 (`43 * F(n) ≥ 51 * n - 46`) -/

theorem simple_three_good_of_43e_le {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hGc : G.IsConnected) (hGe : 43 * G.edgeCount ≤ 51 * n - 4) :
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
      let k := (4 * p) / 43
      have hk_mul : 43 * k ≤ 4 * p := by
        have := Nat.div_mul_le_self (4 * p) 43
        omega
      have hp_lt : 4 * p < 43 * (k + 1) := by
        have hdm := Nat.div_add_mod (4 * p) 43
        have hmod : (4 * p) % 43 < 43 := Nat.mod_lt _ (by omega)
        dsimp only [k]; omega
      have hG_le : G.edgeCount ≤ n + k := by
        have h51 : 51 * n - 4 = 43 * n + 4 * p := by dsimp only [p]; omega
        omega
      refine reduce_to_core (by omega) R htf hdegR (fun H hmc hkk' => ?_) n (by omega) (Nat.le_refl n) G hGc hG_le
      exact core_embeds_of_43k_le_4p H R hmc htf (by omega)

theorem erdos_1182_three_good {n : Nat} (hn : 4 ≤ n) (G : PropGraph n)
    (hGc : G.IsConnected) (hGe : 43 * G.edgeCount ≤ 51 * n - 4) :
    G.IsThreeGood := by
  intro R htf
  rw [PropGraph.embedsInCompl_iff]
  exact simple_three_good_of_43e_le hn G.toSimpleGraph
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
    43 * F n ≥ 51 * n - 46 := by
  let q := (51 * n - 4) / 43
  have hq_mul : 43 * q ≤ 51 * n - 4 := by
    have := Nat.div_mul_le_self (51 * n - 4) 43
    omega
  have hq_ge : 51 * n - 4 < 43 * (q + 1) := by
    have hdm := Nat.div_add_mod (51 * n - 4) 43
    have hmod : (51 * n - 4) % 43 < 43 := Nat.mod_lt _ (by omega)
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
    exact erdos_1182_three_good hn G hGc (Nat.le_trans (Nat.mul_le_mul_left 43 hGe) hq_mul)
  have hq_le_F : q ≤ F n := le_foldl_max _ 0 q hq_mem
  omega

theorem erdos_1182_beats_v4_at_22 :
    F 22 ≥ 26 := by
  have hlb := erdos_1182_lower_bound 22 (by decide)
  omega

theorem erdos_1182_beats_v4_record (n : Nat) (hn : 2067 ≤ n) :
    539 * F n > 639 * n := by
  have hlb := erdos_1182_lower_bound n (by omega)
  omega

theorem erdos_1182_beats_v3_record (n : Nat) (hn : 1243 ≤ n) :
    27 * F n > 32 * n := by
  have hlb := erdos_1182_lower_bound n (by omega)
  omega

theorem erdos_1182_beats_v2_record (n : Nat) (hn : 254 ≤ n) :
    11 * F n > 13 * n := by
  have hlb := erdos_1182_lower_bound n (by omega)
  omega

theorem erdos_1182_beats_seven_sixths (n : Nat) (hn : 56 ≤ n) :
    6 * F n > 7 * n := by
  have hlb := erdos_1182_lower_bound n (by omega)
  omega

end Erdos1182LowerBound

end
