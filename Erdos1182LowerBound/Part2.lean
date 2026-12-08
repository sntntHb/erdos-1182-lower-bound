module

public import Erdos1182LowerBound.Part1

/-! # Erdős #1182 lower bound — Part 2 (Section 5c) -/

@[expose] public section

namespace Erdos1182LowerBound

/-! ## Section 5c: Maximal Matching Split CS, Core Subset Bound, Prefix-Spread König, and Abel Contradiction -/

theorem exists_maximal_matching_in {p : Nat} (R : SimpleGraph p) :
    ∀ (k : Nat) (W : List (Fin p)), W.length ≤ k → W.Nodup →
      ∃ (M_W : List (Fin p × Fin p)) (U : List (Fin p)),
        (∀ pr ∈ M_W, pr.1 ∈ W ∧ pr.2 ∈ W ∧ R.adj pr.1 pr.2 = true) ∧
        (M_W.flatMap fun pr => [pr.1, pr.2]).Nodup ∧
        U.Nodup ∧
        (∀ x ∈ U, x ∈ W) ∧
        (∀ x ∈ U, ∀ pr ∈ M_W, x ≠ pr.1 ∧ x ≠ pr.2) ∧
        2 * M_W.length + U.length = W.length ∧
        R.IsIndep U
  | 0, W, hlen, _ => by
    have hW : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hW
    exact ⟨[], [], by simp, List.nodup_nil, List.nodup_nil, by simp, by simp, by simp, ⟨List.nodup_nil, by simp⟩⟩
  | k + 1, W, hlen, hnd => by
    by_cases hedge : ∃ a ∈ W, ∃ b ∈ W, R.adj a b = true
    · rcases hedge with ⟨a, haW, b, hbW, hab⟩
      have hne : a ≠ b := fun h => by subst h; rw [R.loopless] at hab; cases hab
      let W' := (W.erase a).erase b
      have hnd1 : (W.erase a).Nodup := hnd.erase a
      have hnd' : W'.Nodup := hnd1.erase b
      have hb_er : b ∈ W.erase a := (List.mem_erase_of_ne hne.symm).mpr hbW
      have hlen1 : (W.erase a).length + 1 = W.length := length_erase_of_mem haW
      have hlen2 : W'.length + 1 = (W.erase a).length := length_erase_of_mem hb_er
      have hW'_sub : ∀ x ∈ W', x ∈ W ∧ x ≠ a ∧ x ≠ b := fun x hx => by
        have h1 : x ∈ W.erase a := List.mem_of_mem_erase hx
        have hxb : x ≠ b := fun h => by
          subst h; exact (List.Nodup.not_mem_erase hnd1) hx
        have hxa : x ≠ a := fun h => by
          subst h; exact (List.Nodup.not_mem_erase hnd) h1
        exact ⟨List.mem_of_mem_erase h1, hxa, hxb⟩
      rcases exists_maximal_matching_in R k W' (by omega) hnd' with
        ⟨M', U, hM', hM'nd, hUnd, hUsub, hUdisj, hcnt, hUind⟩
      refine ⟨(a, b) :: M', U, ?_, ?_, hUnd, fun x hx => (hW'_sub x (hUsub x hx)).1, ?_, ?_, hUind⟩
      · intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpr'
        · exact ⟨haW, hbW, hab⟩
        · rcases hM' pr hpr' with ⟨h1, h2, h3⟩
          exact ⟨(hW'_sub _ h1).1, (hW'_sub _ h2).1, h3⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨?_, ?_, hM'nd⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hfm
          · exact hne rfl
          · rcases List.mem_flatMap.mp hfm with ⟨pr, hpr, hpr_mem⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr_mem
            rcases hpr_mem with rfl | rfl
            · exact (hW'_sub _ (hM' pr hpr).1).2.1 rfl
            · exact (hW'_sub _ (hM' pr hpr).2.1).2.1 rfl
        · intro hfm
          rcases List.mem_flatMap.mp hfm with ⟨pr, hpr, hpr_mem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr_mem
          rcases hpr_mem with rfl | rfl
          · exact (hW'_sub _ (hM' pr hpr).1).2.2 rfl
          · exact (hW'_sub _ (hM' pr hpr).2.1).2.2 rfl
      · intro x hx pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpr'
        · exact ⟨(hW'_sub x (hUsub x hx)).2.1, (hW'_sub x (hUsub x hx)).2.2⟩
        · exact hUdisj x hx pr hpr'
      · simp only [List.length_cons]; omega
    · refine ⟨[], W, by simp, List.nodup_nil, hnd, fun _ hx => hx, by simp, by simp, ⟨hnd, ?_⟩⟩
      intro x hx y hy
      cases hxy : R.adj x y
      · rfl
      · exact False.elim (hedge ⟨x, hx, y, hy, hxy⟩)

theorem pair_c_sum_ge_of_tf {p : Nat} (R : SimpleGraph p) (htf : R.IsTriangleFree)
    (I_sub : List (Fin p)) (a b : Fin p) (hab : R.adj a b = true) :
    I_sub.length ≤ (I_sub.filter fun x => !(R.adj x a)).length +
                   (I_sub.filter fun x => !(R.adj x b)).length := by
  induction I_sub with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    cases hxa : R.adj x a <;> cases hxb : R.adj x b <;> simp
    · omega
    · omega
    · omega
    · exfalso
      have hxba : R.adj x b = false := htf x a b hxa hab
      rw [hxba] at hxb; cases hxb

theorem list_sum_split_of_sub {α : Type} [DecidableEq α]
    (W W1 : List α) (hW : W.Nodup) (hW1 : W1.Nodup) (hsub : ∀ x ∈ W1, x ∈ W) (f : α → Nat) :
    (W.map f).sum = (W1.map f).sum + ((W.filter fun x => !(decide (x ∈ W1))).map f).sum := by
  have hpart := filter_sum_partition W (fun x => decide (x ∈ W1)) f
  have hperm_eq : ∀ (A B : List α), A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) → (A.map f).sum = (B.map f).sum := by
    intro A
    induction A with
    | nil =>
      intro B _ _ hiff
      cases B with
      | nil => rfl
      | cons b bs => exfalso; exact absurd ((hiff b).mpr (List.mem_cons_self ..)) (by simp)
    | cons a as ih =>
      intro B hAnd hBnd hiff
      have haB : a ∈ B := (hiff a).mp (List.mem_cons_self ..)
      have ha_nas : a ∉ as := (List.nodup_cons.mp hAnd).1
      have has_nd : as.Nodup := (List.nodup_cons.mp hAnd).2
      have hBer_nd : (B.erase a).Nodup := hBnd.erase a
      have hiff' : ∀ x, x ∈ as ↔ x ∈ B.erase a := by
        intro x
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun h => False.elim (ha_nas h), fun h => False.elim ((List.Nodup.not_mem_erase hBnd) h)⟩
        · rw [List.mem_erase_of_ne hxa, ← hiff x]
          simp [hxa]
      have hsumB := sum_map_erase_eq B hBnd a f
      have hB_eq : (B.map fun x => if x = a then 0 else f x).sum + f a = (B.map f).sum := by
        clear hiff hiff' hsumB
        induction B with
        | nil => simp at haB
        | cons y ys ihB =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp haB with rfl | hays
          · have hny : a ∉ ys := (List.nodup_cons.mp hBnd).1
            have hz : (ys.map fun x => if x = a then 0 else f x).sum = (ys.map f).sum := by
              congr 1; apply List.map_congr_left; intro z hz
              have hne : z ≠ a := fun h => by subst h; exact hny hz
              simp only [hne, ↓reduceIte]
            simp only [↓reduceIte, hz]; omega
          · have hnd_ys := (List.nodup_cons.mp hBnd).2
            have hny : y ≠ a := fun h => by subst h; exact (List.nodup_cons.mp hBnd).1 hays
            have ihB' := ihB hnd_ys hays (hnd_ys.erase a)
            simp only [hny, ↓reduceIte]
            omega
      simp only [List.map_cons, List.sum_cons]
      rw [ih (B.erase a) has_nd hBer_nd hiff']
      omega
  have hfeq : ((W.filter fun x => decide (x ∈ W1)).map f).sum = (W1.map f).sum := by
    apply hperm_eq _ _ (hW.filter _) hW1
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  rw [← hpart, hfeq]

theorem sum_flatMap_pairs {α : Type} (M : List (α × α)) (f : α → Nat) :
    ((M.flatMap fun pr => [pr.1, pr.2]).map f).sum = (M.map fun pr => f pr.1 + f pr.2).sum := by
  induction M with
  | nil => simp
  | cons pr ms ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons, ih]
    omega

theorem length_flatMap_pairs {α : Type} (M : List (α × α)) :
    (M.flatMap fun pr => [pr.1, pr.2]).length = 2 * M.length := by
  induction M with
  | nil => simp
  | cons pr ms ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

theorem matching_split_totalW_linear_bound {p : Nat} (R : SimpleGraph p)
    (htf : R.IsTriangleFree) (M dm j S_win : Nat)
    (hImax : ∀ J : List (Fin p), R.IsIndep J → J.length ≤ M)
    (W I_sub : List (Fin p)) (hW_nd : W.Nodup)
    (hW_len : W.length = M + dm) (hI_len : I_sub.length = j)
    (hdm_lt : dm < M) (hdm_pos : 1 ≤ dm)
    (hS_eq : (I_sub.map fun a => (W.filter fun y => !(R.adj a y)).length).sum = j * dm + S_win) :
    let m0 := (dm + 1) / 2
    let eps := 2 * m0 - dm
    let b2 := M - eps
    let wfn : Fin p → Fin p → Nat := fun a b => (W.filter fun y => !(R.adj a y) && !(R.adj b y)).length
    let totalW := (I_sub.map fun a => ((I_sub.erase a).map fun b => wfn a b).sum).sum
    j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) + 4 * (j * (dm - eps)) * S_win ≤
      4 * b2 * totalW + 4 * b2 * j * dm + 4 * b2 * S_win := by
  intro m0 eps b2 wfn totalW
  have hm0_pos : 1 ≤ m0 := by dsimp only [m0]; omega
  have heps_eq : dm + eps = 2 * m0 := by dsimp only [m0, eps]; omega
  have heps_le1 : eps ≤ 1 := by dsimp only [m0, eps]; omega
  have hb2_pos : 1 ≤ b2 := by dsimp only [b2]; omega
  rcases exists_maximal_matching_in R W.length W (Nat.le_refl _) hW_nd with
    ⟨M_W, U, hMW_mem, hMW_nd, hU_nd, hU_sub, hU_disj, hcnt, hU_ind⟩
  have hU_le_M : U.length ≤ M := hImax U hU_ind
  have hm0_le : m0 ≤ M_W.length := by omega
  let M0 := M_W.take m0
  have hM0_len : M0.length = m0 := List.length_take_of_le hm0_le
  have hM0_sub : ∀ pr ∈ M0, pr ∈ M_W := fun pr hpr =>
    (List.take_append_drop m0 M_W) ▸ List.mem_append_left _ hpr
  let W1 := M0.flatMap fun pr => [pr.1, pr.2]
  have hW1_nd : W1.Nodup := by
    have happ : M0.flatMap (fun pr => [pr.1, pr.2]) ++ (M_W.drop m0).flatMap (fun pr => [pr.1, pr.2]) =
        M_W.flatMap (fun pr => [pr.1, pr.2]) := by
      rw [← List.flatMap_append, List.take_append_drop]
    exact (List.nodup_append.mp (happ.symm ▸ hMW_nd)).1
  have hW1_len : W1.length = 2 * m0 := by dsimp only [W1]; rw [length_flatMap_pairs, hM0_len]
  have hW1_sub : ∀ x ∈ W1, x ∈ W := fun x hx => by
    rcases List.mem_flatMap.mp hx with ⟨pr, hpr, hpr_mem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr_mem
    rcases hpr_mem with rfl | rfl
    · exact (hMW_mem pr (hM0_sub pr hpr)).1
    · exact (hMW_mem pr (hM0_sub pr hpr)).2.1
  let W2 := W.filter fun x => !(decide (x ∈ W1))
  have hW2_len : W2.length = b2 := by
    have h1 := list_sum_split_of_sub W W1 hW_nd hW1_nd hW1_sub (fun _ => 1)
    simp only [sum_map_const, Nat.mul_one] at h1
    dsimp only [W2, b2] at *; omega
  let c : Fin p → Nat := fun y => (I_sub.filter fun a => !(R.adj a y)).length
  have hc_sum_eq : (W.map c).sum = j * dm + S_win := by
    calc (W.map c).sum
        = (W.map fun y => (I_sub.map fun a => if !(R.adj a y) then 1 else 0).sum).sum := by
          congr 1; apply List.map_congr_left; intro y _; exact filter_length_eq_sum_ite _ _
      _ = (I_sub.map fun a => (W.map fun y => if !(R.adj a y) then 1 else 0).sum).sum :=
          sum_sum_swap W I_sub _
      _ = (I_sub.map fun a => (W.filter fun y => !(R.adj a y)).length).sum := by
          congr 1; apply List.map_congr_left; intro a _; exact (filter_length_eq_sum_ite _ _).symm
      _ = j * dm + S_win := hS_eq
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
      dsimp only [c]; omega
    rw [hconst, sum_map_const]
  have hsq_eq : (W.map fun y => c y * c y).sum = totalW + (j * dm + S_win) := by
    rw [← hc_sum_eq, htot_eq, ← sum_map_add]
    congr 1; apply List.map_congr_left; intro y _
    cases hy : c y with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  let s1 := (W1.map c).sum
  let s2 := (W2.map c).sum
  let q1 := (W1.map fun y => c y * c y).sum
  let q2 := (W2.map fun y => c y * c y).sum
  have hs_split : s1 + s2 = j * dm + S_win := by
    have h := list_sum_split_of_sub W W1 hW_nd hW1_nd hW1_sub c
    rw [hc_sum_eq] at h; exact h.symm
  have hq_split : q1 + q2 = totalW + (j * dm + S_win) := by
    have h := list_sum_split_of_sub W W1 hW_nd hW1_nd hW1_sub (fun y => c y * c y)
    rw [hsq_eq] at h; exact h.symm
  have hs1_ge : m0 * j ≤ s1 := by
    dsimp only [s1, W1]
    rw [sum_flatMap_pairs]
    have hpair : ∀ pr ∈ M0, j ≤ c pr.1 + c pr.2 := fun pr hpr => by
      have hadj := (hMW_mem pr (hM0_sub pr hpr)).2.2
      have hge := pair_c_sum_ge_of_tf R htf I_sub pr.1 pr.2 hadj
      rw [hI_len] at hge; exact hge
    have hsum_le : (M0.map fun _ => j).sum ≤ (M0.map fun pr => c pr.1 + c pr.2).sum :=
      sum_map_le M0 _ _ hpair
    rw [sum_map_const, hM0_len] at hsum_le
    exact hsum_le
  have hcs1 : s1 * s1 ≤ (2 * m0) * q1 := by
    have h := list_cauchy_schwarz W1 c; rw [hW1_len] at h; exact h
  have hcs2 : s2 * s2 ≤ b2 * q2 := by
    have h := list_cauchy_schwarz W2 c; rw [hW2_len] at h; exact h
  let x : Nat := s1 - m0 * j
  have hs1_x : s1 = m0 * j + x := by dsimp only [x]; omega
  have hz_cs1 : (s1 : Int) * s1 ≤ (2 * m0 : Int) * q1 := by
    have := Int.ofNat_le.mpr hcs1
    simp only [natCast_mul_eq] at this; exact this
  have hz_cs2 : (s2 : Int) * s2 ≤ (b2 : Int) * q2 := by
    have := Int.ofNat_le.mpr hcs2
    simp only [natCast_mul_eq] at this; exact this
  have hcomb : (4 * b2 : Int) * (s1 * s1) + (8 * m0 : Int) * (s2 * s2) ≤
      (4 * b2 : Int) * ((2 * m0) * (q1 + q2)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hz_cs1 (by omega : (0 : Int) ≤ 4 * b2)
    have h2 := Int.mul_le_mul_of_nonneg_left hz_cs2 (by omega : (0 : Int) ≤ 8 * m0)
    grind
  have hs2_z : (s2 : Int) = (j : Int) * dm + S_win - ((m0 : Int) * j + x) := by
    have h := congrArg (fun n : Nat => (n : Int)) hs_split
    simp only [natCast_add_eq, natCast_mul_eq] at h
    have hx := congrArg (fun n : Nat => (n : Int)) hs1_x
    simp only [natCast_add_eq, natCast_mul_eq] at hx
    omega
  have hs1_z : (s1 : Int) = (m0 : Int) * j + x := by
    have hx := congrArg (fun n : Nat => (n : Int)) hs1_x
    simp only [natCast_add_eq, natCast_mul_eq] at hx; exact hx
  have heps_z : (dm : Int) + eps = 2 * m0 := by
    have h := congrArg (fun n : Nat => (n : Int)) heps_eq
    simp only [natCast_add_eq, natCast_mul_eq] at h; exact h
  have hb2_z : (b2 : Int) = (M : Int) - eps := by
    have h : b2 + eps = M := by dsimp only [b2]; omega
    have hz := congrArg (fun n : Nat => (n : Int)) h
    simp only [natCast_add_eq] at hz; omega
  have hq_z : (q1 : Int) + q2 = (totalW : Int) + (j : Int) * dm + S_win := by
    have h := congrArg (fun n : Nat => (n : Int)) hq_split
    simp only [natCast_add_eq, natCast_mul_eq] at h; omega
  have hdm_sub_z : ((dm - eps : Nat) : Int) = (dm : Int) - eps := by
    rw [Int.ofNat_sub (by omega : eps ≤ dm)]
  have hsos : (0 : Int) ≤
      (4 : Int) * (M - dm) * (dm + eps) * j * x +
      (4 : Int) * (dm + eps) * ((S_win : Int) - x) * ((S_win : Int) - x) +
      (4 : Int) * (M - eps) * x * x := by
    have h1 : (0 : Int) ≤ 4 * ((M : Int) - dm) * (dm + eps) * j * x := by
      have ha : (0 : Int) ≤ 4 * ((M : Int) - dm) := by omega
      have hb : (0 : Int) ≤ (dm : Int) + eps := by omega
      have hc : (0 : Int) ≤ (j : Int) * x := Int.mul_nonneg (by omega) (by omega)
      have hab := Int.mul_nonneg ha hb
      have := Int.mul_nonneg hab hc
      grind
    have h2 : (0 : Int) ≤ 4 * ((dm : Int) + eps) * ((S_win : Int) - x) * ((S_win : Int) - x) := by
      have ha : (0 : Int) ≤ 4 * ((dm : Int) + eps) := by omega
      have hb : (0 : Int) ≤ ((S_win : Int) - x) * ((S_win : Int) - x) := int_sq_nonneg _
      have := Int.mul_nonneg ha hb
      grind
    have h3 : (0 : Int) ≤ 4 * ((M : Int) - eps) * x * x := by
      have ha : (0 : Int) ≤ 4 * ((M : Int) - eps) := by omega
      have hb : (0 : Int) ≤ (x : Int) * x := int_sq_nonneg _
      have := Int.mul_nonneg ha hb
      grind
    omega
  let diff : Int := (4 * b2 : Int) * totalW + 4 * b2 * j * dm + 4 * b2 * S_win -
      ((j : Int) * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) + 4 * (j * (dm - eps)) * S_win)
  have hid : (2 * m0 : Int) * diff =
      ((4 * b2 : Int) * ((2 * m0) * (q1 + q2)) - ((4 * b2 : Int) * (s1 * s1) + (8 * m0 : Int) * (s2 * s2))) +
      ((4 : Int) * (M - dm) * (dm + eps) * j * x +
       (4 : Int) * (dm + eps) * ((S_win : Int) - x) * ((S_win : Int) - x) +
       (4 : Int) * (M - eps) * x * x) := by
    dsimp only [diff]; rw [hq_z, hs1_z, hs2_z, ← heps_z, hb2_z]; grind
  have hmul_nn : (0 : Int) ≤ (2 * m0 : Int) * diff := by
    rw [hid]; omega
  have hdiff_nn : (0 : Int) ≤ diff := by
    by_cases hpos : (0 : Int) ≤ diff
    · exact hpos
    · have hneg : diff ≤ -1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ 2 * m0)
      have hm' : (2 * m0 : Int) * (-1) = -(2 * m0 : Int) := by grind
      rw [hm'] at hm
      exact False.elim (by omega)
  have hcast_le : ((j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) + 4 * (j * (dm - eps)) * S_win : Nat) : Int) ≤
      ((4 * b2 * totalW + 4 * b2 * j * dm + 4 * b2 * S_win : Nat) : Int) := by
    dsimp only [diff] at hdiff_nn
    simp only [natCast_add_eq, natCast_mul_eq, hdm_sub_z]
    grind
  exact Int.ofNat_le.mp hcast_le

theorem s2_subset_bound_of_minCore {ℓ k : Nat} (H : SimpleGraph ℓ) (hmc : H.IsMinCore k)
    (hℓ : 0 < ℓ) (A T : List (Fin ℓ)) (hA_nd : A.Nodup) (hT_nd : T.Nodup)
    (hA_sub : ∀ u ∈ A, u ∈ coreS2 H) (hT_sub : ∀ v ∈ T, v ∈ coreV3 H)
    (hboth : ∀ u ∈ A, s2Nbr1 H hℓ u ∈ T ∧ s2Nbr2 H hℓ u ∈ T) :
    2 * A.length ≤ 3 * T.length + coreDelta H := by
  have hsum_deg_le : (T.map fun v => H.deg v).sum ≤ 3 * T.length + coreDelta H := by
    have hV3_nd : (coreV3 H).Nodup := (List.nodup_finRange ℓ).filter _
    have hpart := list_sum_split_of_sub (coreV3 H) T hV3_nd hT_nd hT_sub (fun v => H.deg v - 3)
    have hT_ex : (T.map fun v => H.deg v - 3).sum ≤ coreDelta H := by
      dsimp only [coreDelta]; omega
    have h3 : (T.map fun v => H.deg v).sum = 3 * T.length + (T.map fun v => H.deg v - 3).sum := by
      have hcongr : (T.map fun v => H.deg v) = (T.map fun v => 3 + (H.deg v - 3)) := by
        apply List.map_congr_left; intro v hv
        have hv3 := (List.mem_filter.mp (hT_sub v hv)).2
        simp only [decide_eq_true_eq] at hv3; omega
      rw [hcongr, sum_map_add, sum_map_const, Nat.mul_comm]
    omega
  have hcount_le : 2 * A.length ≤ (T.map fun v => H.deg v).sum := by
    have h2 : 2 * A.length = (A.map fun _ => 2).sum := by rw [sum_map_const, Nat.mul_comm]
    have hle1 : (A.map fun _ => 2).sum ≤ (A.map fun u => (T.filter fun v => H.adj u v).length).sum := by
      apply sum_map_le; intro u hu
      rcases s2Nbr_props H hmc hℓ u (hA_sub u hu) with ⟨h1, h2a, hne, _, _, _⟩
      rcases hboth u hu with ⟨hm1, hm2⟩
      have hsub2 : ∀ x ∈ [s2Nbr1 H hℓ u, s2Nbr2 H hℓ u], x ∈ T.filter (fun v => H.adj u v) := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_filter.mpr ⟨hm1, h1⟩
        · exact List.mem_filter.mpr ⟨hm2, h2a⟩
      have hnd2 : ([s2Nbr1 H hℓ u, s2Nbr2 H hℓ u]).Nodup := by simp [hne]
      exact length_le_of_nodup_subset _ _ hnd2 hsub2
    have hswap : (A.map fun u => (T.filter fun v => H.adj u v).length).sum =
        (T.map fun v => (A.filter fun u => H.adj u v).length).sum := by
      calc (A.map fun u => (T.filter fun v => H.adj u v).length).sum
          = (A.map fun u => (T.map fun v => if H.adj u v then 1 else 0).sum).sum := by
            congr 1; apply List.map_congr_left; intro u _; exact filter_length_eq_sum_ite _ _
        _ = (T.map fun v => (A.map fun u => if H.adj u v then 1 else 0).sum).sum := sum_sum_swap A T _
        _ = (T.map fun v => (A.filter fun u => H.adj u v).length).sum := by
            congr 1; apply List.map_congr_left; intro v _; exact (filter_length_eq_sum_ite _ _).symm
    have hle2 : (T.map fun v => (A.filter fun u => H.adj u v).length).sum ≤ (T.map fun v => H.deg v).sum := by
      apply sum_map_le; intro v _
      apply length_le_of_nodup_subset _ _ (hA_nd.filter _)
      intro u hu
      have hu' := List.mem_filter.mp hu
      exact List.mem_filter.mpr ⟨List.mem_finRange u, by rw [H.symm]; exact hu'.2⟩
    omega
  omega

theorem bipartite_matching_of_prefix_spread_konig {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : α → β → Bool) (U : List α) (V : List β) (r d_min dm : Nat) (δu : α → Nat)
    (hU : U.Nodup) (hV : V.Nodup) (hrU : r ≤ U.length) (hd_lt : d_min < r - 1)
    (hdegMin : ∀ u ∈ U, d_min ≤ (V.filter fun v => E u v).length)
    (hdegMax : ∀ u ∈ U, (V.filter fun v => E u v).length ≤ dm + δu u) :
    (∃ M : List (α × β),
      M.length ≥ r ∧
      (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧
      (∀ p ∈ M, p.1 ∈ U ∧ p.2 ∈ V ∧ E p.1 p.2 = true)) ∨
    (∃ C : List α,
      C.Nodup ∧
      (∀ u ∈ C, u ∈ U) ∧
      C.length ≤ r - 1 - d_min ∧
      (U.map fun u => (V.filter fun v => E u v).length).sum ≤
        max (U.length * (r - 1)) ((r - 1 - d_min) * dm + (U.length - (r - 1 - d_min)) * d_min) +
        (C.map δu).sum) := by
  let alp := r - 1 - d_min
  by_cases hHall : ∀ S : List α, S.Nodup → (∀ x ∈ S, x ∈ U) →
      S.length ≤ (bipNbr E S V).length + (U.length - r)
  · left
    have hdef := hall_deficiency E U V (U.length - r) hU hV (Nat.sub_le _ _) hHall
    rcases hdef with ⟨M, hMlen, hM1, hM2, hMmem⟩
    exact ⟨M, by omega, hM1, hM2, hMmem⟩
  · right
    have hex : ∃ S : List α, S.Nodup ∧ (∀ x ∈ S, x ∈ U) ∧
        (bipNbr E S V).length + (U.length - r) < S.length := by
      apply Classical.byContradiction; intro hno
      apply hHall; intro S hSnd hSsub
      apply Classical.byContradiction; intro hgt
      exact hno ⟨S, hSnd, hSsub, by omega⟩
    rcases hex with ⟨S, hSnd, hSsub, hlt⟩
    have hSne : S ≠ [] := fun h => by subst h; simp at hlt
    rcases List.exists_mem_of_ne_nil S hSne with ⟨u₀, hu₀⟩
    have hb_ge : d_min ≤ (bipNbr E S V).length := by
      have h1 := hdegMin u₀ (hSsub u₀ hu₀)
      have h2 : (V.filter fun v => E u₀ v).length ≤ (bipNbr E S V).length := by
        apply length_le_of_nodup_subset _ _ (hV.filter _)
        intro y hy; rw [List.mem_filter] at hy
        exact (mem_bipNbr E S V y).mpr ⟨hy.1, u₀, hu₀, hy.2⟩
      omega
    let C := U.filter fun x => !(decide (x ∈ S))
    have hCnd : C.Nodup := hU.filter _
    have hCsub : ∀ u ∈ C, u ∈ U := fun u hu => (List.mem_filter.mp hu).1
    have hS_split : S.length + C.length = U.length := by
      have hpart := filter_add_filter_not U (fun x => decide (x ∈ S))
      have heq1 : (U.filter fun x => decide (x ∈ S)).length = S.length := by
        have h1 : (U.filter fun x => decide (x ∈ S)).length ≤ S.length :=
          length_le_of_nodup_subset _ _ (hU.filter _) (fun x hx => by
            have := (List.mem_filter.mp hx).2; simp at this; exact this)
        have h2 : S.length ≤ (U.filter fun x => decide (x ∈ S)).length :=
          length_le_of_nodup_subset _ _ hSnd (fun x hx => List.mem_filter.mpr ⟨hSsub x hx, by simp [hx]⟩)
        omega
      dsimp only [C]; omega
    let a := C.length
    let b := (bipNbr E S V).length
    have hab_le : a + b ≤ r - 1 := by dsimp only [a, b]; omega
    have ha_le : a ≤ alp := by dsimp only [alp]; omega
    have hsum_part := filter_sum_partition U (fun x => decide (x ∈ S)) (fun u => (V.filter fun v => E u v).length)
    have hC_le : (C.map fun u => (V.filter fun v => E u v).length).sum ≤ a * dm + (C.map δu).sum := by
      calc (C.map fun u => (V.filter fun v => E u v).length).sum
          ≤ (C.map fun u => dm + δu u).sum := sum_map_le C _ _ (fun u hu => hdegMax u (hCsub u hu))
        _ = (C.map fun _ => dm).sum + (C.map δu).sum := sum_map_add C (fun _ => dm) δu
        _ = a * dm + (C.map δu).sum := by rw [sum_map_const]
    have hS_le : ((U.filter fun x => decide (x ∈ S)).map fun u => (V.filter fun v => E u v).length).sum ≤
        (r - 1 - a) * (U.length - a) := by
      have hUS_len : (U.filter fun x => decide (x ∈ S)).length = U.length - a := by
        have hpart := filter_add_filter_not U (fun x => decide (x ∈ S))
        dsimp only [a, C]; omega
      have h1 : ((U.filter fun x => decide (x ∈ S)).map fun u => (V.filter fun v => E u v).length).sum ≤
          (U.filter fun x => decide (x ∈ S)).length * b := by
        apply sum_map_le_const; intro u hu
        have huS : u ∈ S := by have := (List.mem_filter.mp hu).2; simp at this; exact this
        apply length_le_of_nodup_subset _ _ (hV.filter _)
        intro y hy; rw [List.mem_filter] at hy
        exact (mem_bipNbr E S V y).mpr ⟨hy.1, u, huS, hy.2⟩
      rw [hUS_len] at h1
      have h2 : (U.length - a) * b ≤ (U.length - a) * (r - 1 - a) := Nat.mul_le_mul_left _ (by omega)
      have hc : (U.length - a) * (r - 1 - a) = (r - 1 - a) * (U.length - a) := Nat.mul_comm _ _
      omega
    let Q0 := U.length * (r - 1)
    let Qa := alp * dm + (U.length - alp) * d_min
    have hconv_max : a * dm + (r - 1 - a) * (U.length - a) ≤ max Q0 Qa := by
      have halp_pos : 0 < alp := by dsimp only [alp]; omega
      have hconv : alp * (a * dm + (r - 1 - a) * (U.length - a)) + alp * a * (alp - a) =
          (alp - a) * Q0 + a * Qa := by
        let rma := r - 1 - a
        have hrma : rma = d_min + (alp - a) := by dsimp only [rma, alp]; omega
        let Uma := U.length - a
        let Umalp := U.length - alp
        have hUmalp : Umalp + alp = U.length := by dsimp only [Umalp, alp]; omega
        let am := alp - a
        have ham : a + am = alp := by dsimp only [am]; omega
        have hUma_eq : Uma = Umalp + am := by dsimp only [Uma, Umalp, am]; omega
        have hrm1 : r - 1 = d_min + alp := by dsimp only [alp]; omega
        dsimp only [Q0, Qa]
        change alp * (a * dm + rma * Uma) + alp * a * am = am * (U.length * (r - 1)) + a * (alp * dm + Umalp * d_min)
        rw [hrma, hrm1, ← hUmalp, hUma_eq, ← ham]
        grind
      have hle_m : (alp - a) * Q0 + a * Qa ≤ alp * max Q0 Qa := by
        have h1 : (alp - a) * Q0 ≤ (alp - a) * max Q0 Qa := Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
        have h2 : a * Qa ≤ a * max Q0 Qa := Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
        have hsum : (alp - a) * max Q0 Qa + a * max Q0 Qa = alp * max Q0 Qa := by
          rw [← Nat.add_mul, Nat.sub_add_cancel ha_le]
        omega
      have hmul : alp * (a * dm + (r - 1 - a) * (U.length - a)) ≤ alp * max Q0 Qa := by omega
      exact Nat.le_of_mul_le_mul_left hmul halp_pos
    refine ⟨C, hCnd, hCsub, ha_le, ?_⟩
    rw [← hsum_part]
    change ((U.filter fun x => decide (x ∈ S)).map fun u => (V.filter fun v => E u v).length).sum +
        (C.map fun u => (V.filter fun v => E u v).length).sum ≤ max Q0 Qa + (C.map δu).sum
    omega

theorem sumUpTo_swap (d : Nat) (g : Nat → Nat → Nat) :
    ∀ j, sumUpTo (fun a => sumUpTo (fun u => g a u) j) d =
         sumUpTo (fun u => sumUpTo (fun a => g a u) d) j
  | 0 => by
    have hz : ∀ m, sumUpTo (fun a => sumUpTo (fun u => g a u) 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [sumUpTo]
        have hz0 : sumUpTo (fun u => g m u) 0 = 0 := rfl
        rw [hz0, ihm]
    exact hz d
  | j + 1 => by
    have hadd : ∀ n (f1 f2 : Nat → Nat),
        sumUpTo (fun a => f1 a + f2 a) n = sumUpTo f1 n + sumUpTo f2 n := by
      intro n f1 f2
      induction n with
      | zero => rfl
      | succ n ihn => simp only [sumUpTo, ihn]; omega
    simp only [sumUpTo, hadd, sumUpTo_swap d g j]

theorem sumUpTo_shift1 (f : Nat → Nat) (hf0 : f 0 = 0) :
    ∀ j, sumUpTo (fun u => f (u + 1)) j = sumUpTo f (j + 1)
  | 0 => by simp [sumUpTo, hf0]
  | j + 1 => by
    have h1 := sumUpTo_shift1 f hf0 j
    calc sumUpTo (fun u => f (u + 1)) (j + 1)
        = sumUpTo (fun u => f (u + 1)) j + f (j + 1) := rfl
      _ = sumUpTo f (j + 1) + f (j + 1) := by rw [h1]
      _ = sumUpTo f (j + 1 + 1) := rfl

theorem abel_uniform_sum_contradiction
    (δ : Nat → Nat) (w_mat : Nat → Nat → Nat) (d j D S_num dt alpha B0_num U_gap : Nat)
    (hj1 : 1 ≤ j) (hanti : ∀ i, δ (i + 1) ≤ δ i) (hU : δ 0 ≤ U_gap)
    (hS_pos : 0 < S_num) (_hB0_pos : 0 < B0_num) (htail : D * alpha ≤ S_num * j)
    (hpref : ∀ a ≤ d, ∀ m, 1 ≤ m → m ≤ j →
      sumUpTo (fun i => w_mat a i) m ≤ if m < 2 then 0 else min ((3 * m + dt) / 2) alpha)
    (hwin : ∀ a ≤ d,
      B0_num + S_num * sumUpTo (fun i => δ (a + i)) j ≤
      D * sumUpTo (fun i => w_mat a i * δ (a + i)) j)
    (hbound : if 2 * S_num < 3 * D
      then U_gap * ((6 * D * D - 4 * D * S_num) * alpha * alpha + 4 * D * S_num * alpha * dt) <
           12 * S_num * (d + 1) * B0_num
      else U_gap * D * D * dt * alpha < 2 * S_num * (d + 1) * B0_num) :
    False := by
  let f : Nat → Nat := fun m => if m < 2 then 0 else min (D * ((3 * m + dt) / 2)) (D * alpha) - S_num * m
  have habel_win : ∀ a ≤ d,
      B0_num ≤ sumUpTo (fun u => f (u + 1) * (δ (a + u) - δ (a + u + 1))) j := by
    intro a ha
    have hind : ∀ n, n ≤ j →
        (D : Int) * (sumUpTo (fun i => w_mat a i * δ (a + i)) n : Int) -
        (S_num : Int) * (sumUpTo (fun i => δ (a + i)) n : Int) ≤
        ((D : Int) * (sumUpTo (fun i => w_mat a i) n : Int) - (S_num : Int) * n) * (δ (a + n) : Int) +
        (sumUpTo (fun u => f (u + 1) * (δ (a + u) - δ (a + u + 1))) n : Int) := by
      intro n hn
      induction n with
      | zero => simp [sumUpTo]
      | succ n ih =>
        have ihn := ih (by omega)
        have hm_pos : 1 ≤ n + 1 := by omega
        have hpn := hpref a ha (n + 1) hm_pos hn
        have hf_ge : (D : Int) * (sumUpTo (fun i => w_mat a i) (n + 1) : Int) -
            (S_num : Int) * (n + 1 : Nat) ≤ (f (n + 1) : Int) := by
          dsimp only [f]
          by_cases hm2 : n + 1 < 2
          · simp only [hm2, ↓reduceIte] at hpn ⊢
            have hp0 : sumUpTo (fun i => w_mat a i) (n + 1) = 0 := by omega
            have hsn : (0 : Int) ≤ (S_num : Int) * ((n + 1 : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
            have hcast_n1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
            rw [hcast_n1] at hsn
            rw [hp0]; simp; omega
          · simp only [hm2, ↓reduceIte] at hpn ⊢
            have hmin1 : D * sumUpTo (fun i => w_mat a i) (n + 1) ≤
                min (D * ((3 * (n + 1) + dt) / 2)) (D * alpha) := by
              have h1 : sumUpTo (fun i => w_mat a i) (n + 1) ≤ (3 * (n + 1) + dt) / 2 :=
                Nat.le_trans hpn (Nat.min_le_left _ _)
              have h2 : sumUpTo (fun i => w_mat a i) (n + 1) ≤ alpha :=
                Nat.le_trans hpn (Nat.min_le_right _ _)
              exact Nat.le_min.mpr ⟨Nat.mul_le_mul_left D h1, Nat.mul_le_mul_left D h2⟩
            by_cases hcb : S_num * (n + 1) ≤ min (D * ((3 * (n + 1) + dt) / 2)) (D * alpha)
            · rw [Int.ofNat_sub hcb]
              have hc1 := Int.ofNat_le.mpr hmin1
              simp only [natCast_mul_eq] at hc1 ⊢; omega
            · have hz0 : min (D * ((3 * (n + 1) + dt) / 2)) (D * alpha) - S_num * (n + 1) = 0 := by omega
              rw [hz0]
              have hc1 : D * sumUpTo (fun i => w_mat a i) (n + 1) ≤ S_num * (n + 1) := by omega
              have hc2 := Int.ofNat_le.mpr hc1
              simp only [natCast_mul_eq] at hc2; omega
        have hstep_δ : δ (a + n + 1) ≤ δ (a + n) := hanti (a + n)
        have hδ_cast : ((δ (a + n) - δ (a + n + 1) : Nat) : Int) =
            (δ (a + n) : Int) - (δ (a + n + 1) : Int) := Int.ofNat_sub hstep_δ
        have hmul_step : ((D : Int) * (sumUpTo (fun i => w_mat a i) (n + 1) : Int) -
            (S_num : Int) * (n + 1 : Nat)) * ((δ (a + n) : Int) - (δ (a + n + 1) : Int)) ≤
            (f (n + 1) : Int) * ((δ (a + n) - δ (a + n + 1) : Nat) : Int) := by
          rw [hδ_cast]
          exact Int.mul_le_mul_of_nonneg_right hf_ge (by omega)
        simp only [sumUpTo, natCast_add_eq, natCast_mul_eq] at ihn hmul_step ⊢
        grind
    have hj_bound := hind j (Nat.le_refl j)
    have hpj : sumUpTo (fun i => w_mat a i) j ≤ alpha := by
      by_cases hj2 : j < 2
      · have h0 := hpref a ha j (by omega) (Nat.le_refl j)
        simp only [hj2, ↓reduceIte] at h0; omega
      · exact Nat.le_trans (hpref a ha j (by omega) (Nat.le_refl j)) (by simp only [hj2, ↓reduceIte]; exact Nat.min_le_right _ _)
    have hDP : D * sumUpTo (fun i => w_mat a i) j ≤ S_num * j :=
      Nat.le_trans (Nat.mul_le_mul_left D hpj) htail
    have hlast_le : ((D : Int) * (sumUpTo (fun i => w_mat a i) j : Int) - (S_num : Int) * j) * (δ (a + j) : Int) ≤ 0 := by
      have h1 : (D : Int) * (sumUpTo (fun i => w_mat a i) j : Int) - (S_num : Int) * j ≤ 0 := by
        have hcm : ((D * sumUpTo (fun i => w_mat a i) j : Nat) : Int) ≤ ((S_num * j : Nat) : Int) := Int.ofNat_le.mpr hDP
        simp only [natCast_mul_eq] at hcm; omega
      have h2 : ((D : Int) * (sumUpTo (fun i => w_mat a i) j : Int) - (S_num : Int) * j) * (δ (a + j) : Int) ≤ 0 * (δ (a + j) : Int) :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      rw [Int.zero_mul] at h2; exact h2
    have hwa := Int.ofNat_le.mpr (hwin a ha)
    simp only [natCast_add_eq, natCast_mul_eq] at hwa
    have hwa' : (B0_num : Int) ≤
        (D : Int) * (sumUpTo (fun i => w_mat a i * δ (a + i)) j : Int) -
        (S_num : Int) * (sumUpTo (fun i => δ (a + i)) j : Int) := by omega
    have hres : (B0_num : Int) ≤ (sumUpTo (fun u => f (u + 1) * (δ (a + u) - δ (a + u + 1))) j : Int) :=
      calc (B0_num : Int)
          ≤ (D : Int) * (sumUpTo (fun i => w_mat a i * δ (a + i)) j : Int) -
            (S_num : Int) * (sumUpTo (fun i => δ (a + i)) j : Int) := hwa'
        _ ≤ ((D : Int) * (sumUpTo (fun i => w_mat a i) j : Int) - (S_num : Int) * j) * (δ (a + j) : Int) +
            (sumUpTo (fun u => f (u + 1) * (δ (a + u) - δ (a + u + 1))) j : Int) := hj_bound
        _ ≤ 0 + (sumUpTo (fun u => f (u + 1) * (δ (a + u) - δ (a + u + 1))) j : Int) :=
            Int.add_le_add_right hlast_le _
        _ = (sumUpTo (fun u => f (u + 1) * (δ (a + u) - δ (a + u + 1))) j : Int) := by omega
    exact Int.ofNat_le.mp hres
  have hsum_all : (d + 1) * B0_num ≤ U_gap * sumUpTo f (j + 1) := by
    have hmono_lt : ∀ (n : Nat) (g1 g2 : Nat → Nat), (∀ a < n, g1 a ≤ g2 a) → sumUpTo g1 n ≤ sumUpTo g2 n := by
      intro n g1 g2 hg
      induction n with
      | zero => simp [sumUpTo]
      | succ k ihk =>
        rw [sumUpTo, sumUpTo]
        exact Nat.add_le_add (ihk (fun a ha => hg a (by omega))) (hg k (by omega))
    have hconst : sumUpTo (fun _ => B0_num) (d + 1) = (d + 1) * B0_num := by
      have hc : ∀ n, sumUpTo (fun _ => B0_num) n = n * B0_num := by
        intro n; induction n with | zero => simp [sumUpTo] | succ n ihn => simp only [sumUpTo, ihn]; grind
      exact hc (d + 1)
    have hs1 : (d + 1) * B0_num ≤ sumUpTo (fun a => sumUpTo (fun u => f (u + 1) * (δ (a + u) - δ (a + u + 1))) j) (d + 1) := by
      rw [← hconst]
      exact hmono_lt (d + 1) _ _ (fun a ha => habel_win a (by omega))
    rw [sumUpTo_swap] at hs1
    have htel_u : ∀ u, sumUpTo (fun a => f (u + 1) * (δ (a + u) - δ (a + u + 1))) (d + 1) ≤
        U_gap * f (u + 1) := by
      intro u
      have hmul_sum : ∀ n (c : Nat) (g : Nat → Nat), sumUpTo (fun a => c * g a) n = c * sumUpTo g n := by
        intro n c g; induction n with | zero => simp [sumUpTo] | succ n ihn => simp only [sumUpTo, ihn, Nat.mul_add]
      rw [hmul_sum]
      have htel := sumUpTo_telescope (fun a => δ (a + u)) (fun a => by rw [show a + 1 + u = a + u + 1 by omega]; exact hanti (a + u)) (d + 1)
      have hdu : δ u ≤ δ 0 := by
        clear htel habel_win hwin hpref
        induction u with
        | zero => exact Nat.le_refl _
        | succ k ihk => exact Nat.le_trans (hanti k) ihk
      have h1 : sumUpTo (fun a => δ (a + u) - δ (a + u + 1)) (d + 1) ≤ U_gap := by
        have htr : (fun a => δ (a + u) - δ (a + u + 1)) = (fun a => (fun b => δ (b + u)) a - (fun b => δ (b + u)) (a + 1)) := by
          funext a; simp [Nat.add_assoc, Nat.add_comm]
        rw [htr]
        exact Nat.le_trans htel (Nat.le_trans (by simpa using hdu) hU)
      calc f (u + 1) * sumUpTo (fun a => δ (a + u) - δ (a + u + 1)) (d + 1)
          ≤ f (u + 1) * U_gap := Nat.mul_le_mul_left _ h1
        _ = U_gap * f (u + 1) := Nat.mul_comm _ _
    have hs2 : sumUpTo (fun u => sumUpTo (fun a => f (u + 1) * (δ (a + u) - δ (a + u + 1))) (d + 1)) j ≤
        sumUpTo (fun u => U_gap * f (u + 1)) j := sumUpTo_mono _ _ htel_u j
    have hmul_sum : ∀ n (c : Nat) (g : Nat → Nat), sumUpTo (fun a => c * g a) n = c * sumUpTo g n := by
      intro n c g; induction n with | zero => simp [sumUpTo] | succ n ihn => simp only [sumUpTo, ihn, Nat.mul_add]
    rw [hmul_sum, sumUpTo_shift1 f (by simp [f])] at hs2
    exact Nat.le_trans hs1 hs2
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte] at hbound
    have habel := abel_lowS_nat D S_num dt alpha (j + 1) hS_pos hlow
    have h12 : 12 * S_num * ((d + 1) * B0_num) ≤ 12 * S_num * (U_gap * sumUpTo f (j + 1)) :=
      Nat.mul_le_mul_left (12 * S_num) hsum_all
    have hmul_eq : 12 * S_num * (U_gap * sumUpTo f (j + 1)) = U_gap * (12 * S_num * sumUpTo f (j + 1)) := by grind
    have h2 : U_gap * (12 * S_num * sumUpTo f (j + 1)) ≤
        U_gap * ((6 * D * D - 4 * D * S_num) * alpha * alpha + 4 * D * S_num * alpha * dt) :=
      Nat.mul_le_mul_left U_gap habel
    have h3 : 12 * S_num * (d + 1) * B0_num = 12 * S_num * ((d + 1) * B0_num) := by grind
    omega
  · simp only [hlow, ↓reduceIte] at hbound
    have h3D : 3 * D ≤ 2 * S_num := by omega
    have habel := abel_highS_nat D S_num dt alpha (j + 1) hS_pos h3D
    have h2s : 2 * S_num * ((d + 1) * B0_num) ≤ 2 * S_num * (U_gap * sumUpTo f (j + 1)) :=
      Nat.mul_le_mul_left (2 * S_num) hsum_all
    have hmul_eq : 2 * S_num * (U_gap * sumUpTo f (j + 1)) = U_gap * (2 * S_num * sumUpTo f (j + 1)) := by grind
    have h2 : U_gap * (2 * S_num * sumUpTo f (j + 1)) ≤ U_gap * (D * D * dt * alpha) :=
      Nat.mul_le_mul_left U_gap habel
    have h3 : 2 * S_num * (d + 1) * B0_num = 2 * S_num * ((d + 1) * B0_num) := by grind
    have h4 : U_gap * (D * D * dt * alpha) = U_gap * D * D * dt * alpha := by grind
    omega


def one5 : P5 := c5 1
theorem ev5_nil (x0 x1 x2 x3 x4 : Nat) : ev5 x0 x1 x2 x3 x4 [] = 0 := rfl

theorem ev_m (d0 x1 dt e3 zp val a0 a1 a2 a3 a4 k : Nat)
    (hv : a0 * d0 + a1 * x1 + a2 * dt + a3 * e3 + a4 * zp + k = val) (p : P5) :
    ev5 d0 x1 dt e3 zp (mulLin5 a0 a1 a2 a3 a4 k p) = val * ev5 d0 x1 dt e3 zp p := by
  rw [← hv]; exact ev5_mulLin5 d0 x1 dt e3 zp a0 a1 a2 a3 a4 k p

def m_Ar1_Mt2 : P5 → P5 := mulLin5 55 19 3 0 0 53
def m_Ar1_dm : P5 → P5 := mulLin5 86 43 5 0 0 43
def m_Ar1_w : P5 → P5 := mulLin5 172 86 10 0 0 86

def hn_Ar1_r1_A0 : P5 := (add5 one5 (fsc5 17 (m_Ar1_w one5)))
def hp_Ar1_r1_A0 : P5 := (m_Ar1_Mt2 (m_Ar1_dm one5))
theorem chk_Ar1_r1_A0 : le5 hn_Ar1_r1_A0 hp_Ar1_r1_A0 = true := by rfl

theorem cert_Ar1_r1_A0 (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (u_z2 : Nat) (Mt2 : Nat) (dm : Nat) (w : Nat) (h_Mt2 : 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 0 * u_z2 + 53 = Mt2) (h_dm : 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 0 * u_z2 + 43 = dm) (h_w : 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 0 * u_z2 + 86 = w) :
    17 * (w : Int) < (Mt2 : Int) * (dm : Int) := by
  have h := le5_sound dt e3 zp u_z1 u_z2 hn_Ar1_r1_A0 hp_Ar1_r1_A0 chk_Ar1_r1_A0
  simp only [hn_Ar1_r1_A0, hp_Ar1_r1_A0, m_Ar1_Mt2, m_Ar1_dm, m_Ar1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m dt e3 zp u_z1 u_z2 Mt2 55 19 3 0 0 53 h_Mt2, ev_m dt e3 zp u_z1 u_z2 dm 86 43 5 0 0 43 h_dm, ev_m dt e3 zp u_z1 u_z2 w 172 86 10 0 0 86 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_Br1_Mt2 : P5 → P5 := mulLin5 12 55 19 3 0 65
def m_Br1_dm : P5 → P5 := mulLin5 3 86 43 5 0 46
def m_Br1_w : P5 → P5 := mulLin5 23 172 86 10 0 109

def hn_Br1_r1_B0 : P5 := (add5 one5 (fsc5 17 (m_Br1_w one5)))
def hp_Br1_r1_B0 : P5 := (m_Br1_Mt2 (m_Br1_dm one5))
theorem chk_Br1_r1_B0 : le5 hn_Br1_r1_B0 hp_Br1_r1_B0 = true := by rfl

theorem cert_Br1_r1_B0 (u : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt2 : Nat) (dm : Nat) (w : Nat) (h_Mt2 : 12 * u + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 65 = Mt2) (h_dm : 3 * u + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 46 = dm) (h_w : 23 * u + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 109 = w) :
    17 * (w : Int) < (Mt2 : Int) * (dm : Int) := by
  have h := le5_sound u dt e3 zp u_z1 hn_Br1_r1_B0 hp_Br1_r1_B0 chk_Br1_r1_B0
  simp only [hn_Br1_r1_B0, hp_Br1_r1_B0, m_Br1_Mt2, m_Br1_dm, m_Br1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u dt e3 zp u_z1 Mt2 12 55 19 3 0 65 h_Mt2, ev_m u dt e3 zp u_z1 dm 3 86 43 5 0 46 h_dm, ev_m u dt e3 zp u_z1 w 23 172 86 10 0 109 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_Av0_M : P5 → P5 := mulLin5 23 86 43 5 0 66
def m_Av0_Mt : P5 → P5 := mulLin5 7 55 19 3 0 26
def m_Av0_dm : P5 → P5 := mulLin5 40 86 43 5 0 83
def m_Av0_s : P5 → P5 := mulLin5 24 55 19 3 0 60
def m_Av0_t : P5 → P5 := mulLin5 16 31 24 2 0 40
def m_Av0_w : P5 → P5 := mulLin5 63 172 86 10 0 149

def hn_Av0_Mj_gt_w : P5 := (add5 one5 (fsc5 17 (m_Av0_s (m_Av0_w one5))))
def hp_Av0_Mj_gt_w : P5 := (m_Av0_M (m_Av0_s (m_Av0_t one5)))
theorem chk_Av0_Mj_gt_w : le5 hn_Av0_Mj_gt_w hp_Av0_Mj_gt_w = true := by rfl
def hn_Av0_wlt : P5 := (add5 one5 (fsc5 17 (m_Av0_w one5)))
def hp_Av0_wlt : P5 := (add5 (fsc5 34 (m_Av0_dm one5)) (m_Av0_Mt (m_Av0_dm one5)))
theorem chk_Av0_wlt : le5 hn_Av0_wlt hp_Av0_wlt = true := by rfl

theorem cert_Av0_Mj_gt_w (d0p : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (M : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M : 23 * d0p + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 66 = M) (h_s : 24 * d0p + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 60 = s) (h_t : 16 * d0p + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 40 = t) (h_w : 63 * d0p + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 149 = w) :
    17 * (s : Int) * w < (M : Int) * t * s := by
  have h := le5_sound d0p dt e3 zp u_z1 hn_Av0_Mj_gt_w hp_Av0_Mj_gt_w chk_Av0_Mj_gt_w
  simp only [hn_Av0_Mj_gt_w, hp_Av0_Mj_gt_w, m_Av0_M, m_Av0_s, m_Av0_t, m_Av0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0p dt e3 zp u_z1 M 23 86 43 5 0 66 h_M, ev_m d0p dt e3 zp u_z1 s 24 55 19 3 0 60 h_s, ev_m d0p dt e3 zp u_z1 t 16 31 24 2 0 40 h_t, ev_m d0p dt e3 zp u_z1 w 63 172 86 10 0 149 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av0_wlt (d0p : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt : Nat) (dm : Nat) (w : Nat) (h_Mt : 7 * d0p + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 26 = Mt) (h_dm : 40 * d0p + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 83 = dm) (h_w : 63 * d0p + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 149 = w) :
    17 * (w : Int) < ((Mt : Int) + 34) * dm := by
  have h := le5_sound d0p dt e3 zp u_z1 hn_Av0_wlt hp_Av0_wlt chk_Av0_wlt
  simp only [hn_Av0_wlt, hp_Av0_wlt, m_Av0_Mt, m_Av0_dm, m_Av0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0p dt e3 zp u_z1 Mt 7 55 19 3 0 26 h_Mt, ev_m d0p dt e3 zp u_z1 dm 40 86 43 5 0 83 h_dm, ev_m d0p dt e3 zp u_z1 w 63 172 86 10 0 149 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_Av1_M : P5 → P5 := mulLin5 23 86 43 5 0 86
def m_Av1_M0 : P5 → P5 := mulLin5 24 55 19 3 0 55
def m_Av1_Mt : P5 → P5 := mulLin5 7 55 19 3 0 38
def m_Av1_Mt1 : P5 → P5 := mulLin5 7 55 19 3 0 55
def m_Av1_W : P5 → P5 := mulLin5 0 0 4 1 0 3
def m_Av1_Wdt : P5 → P5 := mulLin5 0 8 4 1 0 15
def m_Av1_dm : P5 → P5 := mulLin5 40 86 43 5 0 86
def m_Av1_r1 : P5 → P5 := mulLin5 1 0 0 0 0 1
def m_Av1_s : P5 → P5 := mulLin5 24 55 19 3 0 72
def m_Av1_t : P5 → P5 := mulLin5 16 31 24 2 0 48
def m_Av1_tmS : P5 → P5 := mulLin5 16 31 24 2 0 31
def m_Av1_w : P5 → P5 := mulLin5 63 172 86 10 0 172

def hn_Av1_Mj_gt_w : P5 := (add5 one5 (fsc5 17 (m_Av1_s (m_Av1_w one5))))
def hp_Av1_Mj_gt_w : P5 := (m_Av1_M (m_Av1_M0 (m_Av1_t one5)))
theorem chk_Av1_Mj_gt_w : le5 hn_Av1_Mj_gt_w hp_Av1_Mj_gt_w = true := by rfl
def hn_Av1_wlt : P5 := (add5 one5 (fsc5 17 (m_Av1_w one5)))
def hp_Av1_wlt : P5 := (add5 (fsc5 34 (m_Av1_dm one5)) (m_Av1_Mt (m_Av1_dm one5)))
theorem chk_Av1_wlt : le5 hn_Av1_wlt hp_Av1_wlt = true := by rfl
def hn_Av1_D1t : P5 := one5
def hp_Av1_D1t : P5 := (m_Av1_tmS (m_Av1_w one5))
theorem chk_Av1_D1t : le5 hn_Av1_D1t hp_Av1_D1t = true := by rfl
def hn_Av1_S1t : P5 := (add5 one5 (fsc5 17 (m_Av1_w one5)))
def hp_Av1_S1t : P5 := (fsc5 2 (m_Av1_dm (m_Av1_t one5)))
theorem chk_Av1_S1t : le5 hn_Av1_S1t hp_Av1_S1t = true := by rfl
def hn_Av1_bqt : P5 := (add5 (add5 one5 (fsc5 17 (m_Av1_dm (m_Av1_w one5)))) (fsc5 17 (m_Av1_r1 (m_Av1_t (m_Av1_w one5)))))
def hp_Av1_bqt : P5 := (add5 (fsc5 289 (m_Av1_r1 (m_Av1_w one5))) (m_Av1_dm (m_Av1_dm (m_Av1_t one5))))
theorem chk_Av1_bqt : le5 hn_Av1_bqt hp_Av1_bqt = true := by rfl
def hn_Av1_tailt : P5 := (add5 (fsc5 17 (m_Av1_s (m_Av1_w one5))) (fsc5 17 (m_Av1_tmS (m_Av1_w one5))))
def hp_Av1_tailt : P5 := (fsc5 2 (m_Av1_dm (m_Av1_s (m_Av1_t one5))))
theorem chk_Av1_tailt : le5 hn_Av1_tailt hp_Av1_tailt = true := by rfl
def hn_Av1_gt : P5 := (add5 (add5 (fsc5 136 (m_Av1_s (m_Av1_w one5))) (fsc5 17 (m_Av1_W (m_Av1_s (m_Av1_w one5))))) (fsc5 12 (m_Av1_t (m_Av1_tmS (m_Av1_w one5)))))
def hp_Av1_gt : P5 := (add5 (fsc5 16 (m_Av1_dm (m_Av1_s (m_Av1_t one5)))) (fsc5 2 (m_Av1_W (m_Av1_dm (m_Av1_s (m_Av1_t one5))))))
theorem chk_Av1_gt : le5 hn_Av1_gt hp_Av1_gt = true := by rfl
def hn_Av1_hqt : P5 := (add5 (add5 (fsc5 4913 (m_Av1_Wdt (m_Av1_tmS (m_Av1_w one5)))) (fsc5 408 (m_Av1_Mt1 (m_Av1_dm (m_Av1_s (m_Av1_w one5)))))) (fsc5 408 (m_Av1_Mt1 (m_Av1_r1 (m_Av1_s (m_Av1_t (m_Av1_w one5)))))))
def hp_Av1_hqt : P5 := (add5 (fsc5 6936 (m_Av1_Mt1 (m_Av1_r1 (m_Av1_s (m_Av1_w one5))))) (fsc5 24 (m_Av1_Mt1 (m_Av1_dm (m_Av1_dm (m_Av1_s (m_Av1_t one5)))))))
theorem chk_Av1_hqt : le5 hn_Av1_hqt hp_Av1_hqt = true := by rfl

theorem cert_Av1_Mj_gt_w (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (M : Nat) (M0 : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M : 23 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 86 = M) (h_M0 : 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 55 = M0) (h_s : 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 72 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 48 = t) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    17 * (s : Int) * w < (M : Int) * t * M0 := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_Mj_gt_w hp_Av1_Mj_gt_w chk_Av1_Mj_gt_w
  simp only [hn_Av1_Mj_gt_w, hp_Av1_Mj_gt_w, m_Av1_M, m_Av1_M0, m_Av1_s, m_Av1_t, m_Av1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zp u_z1 M 23 86 43 5 0 86 h_M, ev_m d0 dt e3 zp u_z1 M0 24 55 19 3 0 55 h_M0, ev_m d0 dt e3 zp u_z1 s 24 55 19 3 0 72 h_s, ev_m d0 dt e3 zp u_z1 t 16 31 24 2 0 48 h_t, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_wlt (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt : Nat) (dm : Nat) (w : Nat) (h_Mt : 7 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 38 = Mt) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 86 = dm) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    17 * (w : Int) < ((Mt : Int) + 34) * dm := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_wlt hp_Av1_wlt chk_Av1_wlt
  simp only [hn_Av1_wlt, hp_Av1_wlt, m_Av1_Mt, m_Av1_dm, m_Av1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zp u_z1 Mt 7 55 19 3 0 38 h_Mt, ev_m d0 dt e3 zp u_z1 dm 40 86 43 5 0 86 h_dm, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_D1t (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (tmS : Nat) (w : Nat) (h_tmS : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 31 = tmS) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    1 ≤ (w : Int) * tmS := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_D1t hp_Av1_D1t chk_Av1_D1t
  simp only [hn_Av1_D1t, hp_Av1_D1t, m_Av1_tmS, m_Av1_w, one5, ev5_c5, ev_m d0 dt e3 zp u_z1 tmS 16 31 24 2 0 31 h_tmS, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_Av1_S1t (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (dm : Nat) (t : Nat) (w : Nat) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 86 = dm) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 48 = t) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    1 ≤ 2 * (dm : Int) * t - 17 * w := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_S1t hp_Av1_S1t chk_Av1_S1t
  simp only [hn_Av1_S1t, hp_Av1_S1t, m_Av1_dm, m_Av1_t, m_Av1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zp u_z1 dm 40 86 43 5 0 86 h_dm, ev_m d0 dt e3 zp u_z1 t 16 31 24 2 0 48 h_t, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_bqt (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (dm : Nat) (r1 : Nat) (t : Nat) (w : Nat) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 86 = dm) (h_r1 : 1 * d0 + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 1 = r1) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 48 = t) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    1 ≤ ((dm : Int) * dm - 17 * w * r1) * t - (17 * dm * w - 289 * w * r1) := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_bqt hp_Av1_bqt chk_Av1_bqt
  simp only [hn_Av1_bqt, hp_Av1_bqt, m_Av1_dm, m_Av1_r1, m_Av1_t, m_Av1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zp u_z1 dm 40 86 43 5 0 86 h_dm, ev_m d0 dt e3 zp u_z1 r1 1 0 0 0 0 1 h_r1, ev_m d0 dt e3 zp u_z1 t 16 31 24 2 0 48 h_t, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_tailt (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (w : Nat) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 86 = dm) (h_s : 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 72 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 48 = t) (h_tmS : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 31 = tmS) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    17 * ((w : Int) * tmS) ≤ (s : Int) * (2 * dm * t - 17 * w) := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_tailt hp_Av1_tailt chk_Av1_tailt
  simp only [hn_Av1_tailt, hp_Av1_tailt, m_Av1_dm, m_Av1_s, m_Av1_t, m_Av1_tmS, m_Av1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zp u_z1 dm 40 86 43 5 0 86 h_dm, ev_m d0 dt e3 zp u_z1 s 24 55 19 3 0 72 h_s, ev_m d0 dt e3 zp u_z1 t 16 31 24 2 0 48 h_t, ev_m d0 dt e3 zp u_z1 tmS 16 31 24 2 0 31 h_tmS, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_gt (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (W : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (w : Nat) (h_W : 0 * d0 + 0 * dt + 4 * e3 + 1 * zp + 0 * u_z1 + 3 = W) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 86 = dm) (h_s : 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 72 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 48 = t) (h_tmS : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 31 = tmS) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    let D1 := (w : Int) * tmS; let S1 := 2 * (dm : Int) * t - 17 * w; 2 * (6 * t * D1 - 2 * (2 * s) * S1) ≤ (s : Int) * S1 * W := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_gt hp_Av1_gt chk_Av1_gt
  simp only [hn_Av1_gt, hp_Av1_gt, m_Av1_W, m_Av1_dm, m_Av1_s, m_Av1_t, m_Av1_tmS, m_Av1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zp u_z1 W 0 0 4 1 0 3 h_W, ev_m d0 dt e3 zp u_z1 dm 40 86 43 5 0 86 h_dm, ev_m d0 dt e3 zp u_z1 s 24 55 19 3 0 72 h_s, ev_m d0 dt e3 zp u_z1 t 16 31 24 2 0 48 h_t, ev_m d0 dt e3 zp u_z1 tmS 16 31 24 2 0 31 h_tmS, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_hqt (d0 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt1 : Nat) (Wdt : Nat) (dm : Nat) (r1 : Nat) (s : Nat) (t : Nat) (tmS : Nat) (w : Nat) (h_Mt1 : 7 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 55 = Mt1) (h_Wdt : 0 * d0 + 8 * dt + 4 * e3 + 1 * zp + 0 * u_z1 + 15 = Wdt) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 86 = dm) (h_r1 : 1 * d0 + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 1 = r1) (h_s : 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 72 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 48 = t) (h_tmS : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 31 = tmS) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 172 = w) :
    let D1 := (w : Int) * tmS; let bq := ((dm : Int) * dm - 17 * w * r1) * t - (17 * dm * w - 289 * w * r1); 4913 * (Wdt : Int) * D1 ≤ 24 * s * Mt1 * bq := by
  have h := le5_sound d0 dt e3 zp u_z1 hn_Av1_hqt hp_Av1_hqt chk_Av1_hqt
  simp only [hn_Av1_hqt, hp_Av1_hqt, m_Av1_Mt1, m_Av1_Wdt, m_Av1_dm, m_Av1_r1, m_Av1_s, m_Av1_t, m_Av1_tmS, m_Av1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zp u_z1 Mt1 7 55 19 3 0 55 h_Mt1, ev_m d0 dt e3 zp u_z1 Wdt 0 8 4 1 0 15 h_Wdt, ev_m d0 dt e3 zp u_z1 dm 40 86 43 5 0 86 h_dm, ev_m d0 dt e3 zp u_z1 r1 1 0 0 0 0 1 h_r1, ev_m d0 dt e3 zp u_z1 s 24 55 19 3 0 72 h_s, ev_m d0 dt e3 zp u_z1 t 16 31 24 2 0 48 h_t, ev_m d0 dt e3 zp u_z1 tmS 16 31 24 2 0 31 h_tmS, ev_m d0 dt e3 zp u_z1 w 63 172 86 10 0 172 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_Av1_sh0_M0 : P5 → P5 := mulLin5 24 55 19 3 0 79
def m_Av1_sh0_Mt1 : P5 → P5 := mulLin5 7 55 19 3 0 62
def m_Av1_sh0_Wdt : P5 → P5 := mulLin5 0 8 4 1 0 15
def m_Av1_sh0_d0u : P5 → P5 := mulLin5 1 0 0 0 0 1
def m_Av1_sh0_dm : P5 → P5 := mulLin5 40 86 43 5 0 126
def m_Av1_sh0_s : P5 → P5 := mulLin5 24 55 19 3 0 96
def m_Av1_sh0_t : P5 → P5 := mulLin5 16 31 24 2 0 64
def m_Av1_sh0_tmS : P5 → P5 := mulLin5 16 31 24 2 0 47
def m_Av1_sh0_w : P5 → P5 := mulLin5 63 172 86 10 0 235

def hn_Av1_sh0_bat : P5 := (add5 (add5 one5 (fsc5 17 (m_Av1_sh0_dm (m_Av1_sh0_s (m_Av1_sh0_w one5))))) (add5 (fsc5 17 (m_Av1_sh0_dm (m_Av1_sh0_t (m_Av1_sh0_w one5)))) (fsc5 17 (m_Av1_sh0_M0 (m_Av1_sh0_d0u (m_Av1_sh0_t (m_Av1_sh0_w one5)))))))
def hp_Av1_sh0_bat : P5 := (add5 (add5 (fsc5 289 (m_Av1_sh0_dm (m_Av1_sh0_w one5))) (fsc5 289 (m_Av1_sh0_M0 (m_Av1_sh0_d0u (m_Av1_sh0_w one5))))) (m_Av1_sh0_dm (m_Av1_sh0_dm (m_Av1_sh0_s (m_Av1_sh0_t one5)))))
theorem chk_Av1_sh0_bat : le5 hn_Av1_sh0_bat hp_Av1_sh0_bat = true := by rfl
def hn_Av1_sh0_hat : P5 := (add5 (add5 (fsc5 4913 (m_Av1_sh0_Wdt (m_Av1_sh0_tmS (m_Av1_sh0_w one5)))) (fsc5 408 (m_Av1_sh0_Mt1 (m_Av1_sh0_dm (m_Av1_sh0_s (m_Av1_sh0_w one5)))))) (add5 (fsc5 408 (m_Av1_sh0_Mt1 (m_Av1_sh0_dm (m_Av1_sh0_t (m_Av1_sh0_w one5))))) (fsc5 408 (m_Av1_sh0_M0 (m_Av1_sh0_Mt1 (m_Av1_sh0_d0u (m_Av1_sh0_t (m_Av1_sh0_w one5))))))))
def hp_Av1_sh0_hat : P5 := (add5 (add5 (fsc5 6936 (m_Av1_sh0_Mt1 (m_Av1_sh0_dm (m_Av1_sh0_w one5)))) (fsc5 6936 (m_Av1_sh0_M0 (m_Av1_sh0_Mt1 (m_Av1_sh0_d0u (m_Av1_sh0_w one5)))))) (fsc5 24 (m_Av1_sh0_Mt1 (m_Av1_sh0_dm (m_Av1_sh0_dm (m_Av1_sh0_s (m_Av1_sh0_t one5)))))))
theorem chk_Av1_sh0_hat : le5 hn_Av1_sh0_hat hp_Av1_sh0_hat = true := by rfl

theorem cert_Av1_sh0_bat (d0s : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (M0 : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0s + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 79 = M0) (h_d0u : 1 * d0s + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 1 = d0u) (h_dm : 40 * d0s + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 126 = dm) (h_s : 24 * d0s + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 96 = s) (h_t : 16 * d0s + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 64 = t) (h_w : 63 * d0s + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 235 = w) :
    1 ≤ ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w) := by
  have h := le5_sound d0s dt e3 zp u_z1 hn_Av1_sh0_bat hp_Av1_sh0_bat chk_Av1_sh0_bat
  simp only [hn_Av1_sh0_bat, hp_Av1_sh0_bat, m_Av1_sh0_M0, m_Av1_sh0_d0u, m_Av1_sh0_dm, m_Av1_sh0_s, m_Av1_sh0_t, m_Av1_sh0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0s dt e3 zp u_z1 M0 24 55 19 3 0 79 h_M0, ev_m d0s dt e3 zp u_z1 d0u 1 0 0 0 0 1 h_d0u, ev_m d0s dt e3 zp u_z1 dm 40 86 43 5 0 126 h_dm, ev_m d0s dt e3 zp u_z1 s 24 55 19 3 0 96 h_s, ev_m d0s dt e3 zp u_z1 t 16 31 24 2 0 64 h_t, ev_m d0s dt e3 zp u_z1 w 63 172 86 10 0 235 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_sh0_hat (d0s : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (M0 : Nat) (Mt1 : Nat) (Wdt : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (w : Nat) (h_M0 : 24 * d0s + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 79 = M0) (h_Mt1 : 7 * d0s + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 62 = Mt1) (h_Wdt : 0 * d0s + 8 * dt + 4 * e3 + 1 * zp + 0 * u_z1 + 15 = Wdt) (h_d0u : 1 * d0s + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 1 = d0u) (h_dm : 40 * d0s + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 126 = dm) (h_s : 24 * d0s + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 96 = s) (h_t : 16 * d0s + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 64 = t) (h_tmS : 16 * d0s + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 47 = tmS) (h_w : 63 * d0s + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 235 = w) :
    let D1 := (w : Int) * tmS; let ba := ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w); 4913 * (Wdt : Int) * D1 ≤ 24 * Mt1 * ba := by
  have h := le5_sound d0s dt e3 zp u_z1 hn_Av1_sh0_hat hp_Av1_sh0_hat chk_Av1_sh0_hat
  simp only [hn_Av1_sh0_hat, hp_Av1_sh0_hat, m_Av1_sh0_M0, m_Av1_sh0_Mt1, m_Av1_sh0_Wdt, m_Av1_sh0_d0u, m_Av1_sh0_dm, m_Av1_sh0_s, m_Av1_sh0_t, m_Av1_sh0_tmS, m_Av1_sh0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0s dt e3 zp u_z1 M0 24 55 19 3 0 79 h_M0, ev_m d0s dt e3 zp u_z1 Mt1 7 55 19 3 0 62 h_Mt1, ev_m d0s dt e3 zp u_z1 Wdt 0 8 4 1 0 15 h_Wdt, ev_m d0s dt e3 zp u_z1 d0u 1 0 0 0 0 1 h_d0u, ev_m d0s dt e3 zp u_z1 dm 40 86 43 5 0 126 h_dm, ev_m d0s dt e3 zp u_z1 s 24 55 19 3 0 96 h_s, ev_m d0s dt e3 zp u_z1 t 16 31 24 2 0 64 h_t, ev_m d0s dt e3 zp u_z1 tmS 16 31 24 2 0 47 h_tmS, ev_m d0s dt e3 zp u_z1 w 63 172 86 10 0 235 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_Av1_sh1_M0 : P5 → P5 := mulLin5 24 55 19 3 0 110
def m_Av1_sh1_Mt1 : P5 → P5 := mulLin5 7 55 19 3 0 110
def m_Av1_sh1_Wdt : P5 → P5 := mulLin5 0 8 4 1 0 23
def m_Av1_sh1_d0u : P5 → P5 := mulLin5 1 0 0 0 0 0
def m_Av1_sh1_dm : P5 → P5 := mulLin5 40 86 43 5 0 172
def m_Av1_sh1_s : P5 → P5 := mulLin5 24 55 19 3 0 127
def m_Av1_sh1_t : P5 → P5 := mulLin5 16 31 24 2 0 79
def m_Av1_sh1_tmS : P5 → P5 := mulLin5 16 31 24 2 0 62
def m_Av1_sh1_w : P5 → P5 := mulLin5 63 172 86 10 0 344

def hn_Av1_sh1_bat : P5 := (add5 (add5 one5 (fsc5 17 (m_Av1_sh1_dm (m_Av1_sh1_s (m_Av1_sh1_w one5))))) (add5 (fsc5 17 (m_Av1_sh1_dm (m_Av1_sh1_t (m_Av1_sh1_w one5)))) (fsc5 17 (m_Av1_sh1_M0 (m_Av1_sh1_d0u (m_Av1_sh1_t (m_Av1_sh1_w one5)))))))
def hp_Av1_sh1_bat : P5 := (add5 (add5 (fsc5 289 (m_Av1_sh1_dm (m_Av1_sh1_w one5))) (fsc5 289 (m_Av1_sh1_M0 (m_Av1_sh1_d0u (m_Av1_sh1_w one5))))) (m_Av1_sh1_dm (m_Av1_sh1_dm (m_Av1_sh1_s (m_Av1_sh1_t one5)))))
theorem chk_Av1_sh1_bat : le5 hn_Av1_sh1_bat hp_Av1_sh1_bat = true := by rfl
def hn_Av1_sh1_hat : P5 := (add5 (add5 (fsc5 4913 (m_Av1_sh1_Wdt (m_Av1_sh1_tmS (m_Av1_sh1_w one5)))) (fsc5 408 (m_Av1_sh1_Mt1 (m_Av1_sh1_dm (m_Av1_sh1_s (m_Av1_sh1_w one5)))))) (add5 (fsc5 408 (m_Av1_sh1_Mt1 (m_Av1_sh1_dm (m_Av1_sh1_t (m_Av1_sh1_w one5))))) (fsc5 408 (m_Av1_sh1_M0 (m_Av1_sh1_Mt1 (m_Av1_sh1_d0u (m_Av1_sh1_t (m_Av1_sh1_w one5))))))))
def hp_Av1_sh1_hat : P5 := (add5 (add5 (fsc5 6936 (m_Av1_sh1_Mt1 (m_Av1_sh1_dm (m_Av1_sh1_w one5)))) (fsc5 6936 (m_Av1_sh1_M0 (m_Av1_sh1_Mt1 (m_Av1_sh1_d0u (m_Av1_sh1_w one5)))))) (fsc5 24 (m_Av1_sh1_Mt1 (m_Av1_sh1_dm (m_Av1_sh1_dm (m_Av1_sh1_s (m_Av1_sh1_t one5)))))))
theorem chk_Av1_sh1_hat : le5 hn_Av1_sh1_hat hp_Av1_sh1_hat = true := by rfl

theorem cert_Av1_sh1_bat (d0 : Nat) (dts : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (M0 : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 55 * dts + 19 * e3 + 3 * zp + 0 * u_z1 + 110 = M0) (h_d0u : 1 * d0 + 0 * dts + 0 * e3 + 0 * zp + 0 * u_z1 + 0 = d0u) (h_dm : 40 * d0 + 86 * dts + 43 * e3 + 5 * zp + 0 * u_z1 + 172 = dm) (h_s : 24 * d0 + 55 * dts + 19 * e3 + 3 * zp + 0 * u_z1 + 127 = s) (h_t : 16 * d0 + 31 * dts + 24 * e3 + 2 * zp + 0 * u_z1 + 79 = t) (h_w : 63 * d0 + 172 * dts + 86 * e3 + 10 * zp + 0 * u_z1 + 344 = w) :
    1 ≤ ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w) := by
  have h := le5_sound d0 dts e3 zp u_z1 hn_Av1_sh1_bat hp_Av1_sh1_bat chk_Av1_sh1_bat
  simp only [hn_Av1_sh1_bat, hp_Av1_sh1_bat, m_Av1_sh1_M0, m_Av1_sh1_d0u, m_Av1_sh1_dm, m_Av1_sh1_s, m_Av1_sh1_t, m_Av1_sh1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dts e3 zp u_z1 M0 24 55 19 3 0 110 h_M0, ev_m d0 dts e3 zp u_z1 d0u 1 0 0 0 0 0 h_d0u, ev_m d0 dts e3 zp u_z1 dm 40 86 43 5 0 172 h_dm, ev_m d0 dts e3 zp u_z1 s 24 55 19 3 0 127 h_s, ev_m d0 dts e3 zp u_z1 t 16 31 24 2 0 79 h_t, ev_m d0 dts e3 zp u_z1 w 63 172 86 10 0 344 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_sh1_hat (d0 : Nat) (dts : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (M0 : Nat) (Mt1 : Nat) (Wdt : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (w : Nat) (h_M0 : 24 * d0 + 55 * dts + 19 * e3 + 3 * zp + 0 * u_z1 + 110 = M0) (h_Mt1 : 7 * d0 + 55 * dts + 19 * e3 + 3 * zp + 0 * u_z1 + 110 = Mt1) (h_Wdt : 0 * d0 + 8 * dts + 4 * e3 + 1 * zp + 0 * u_z1 + 23 = Wdt) (h_d0u : 1 * d0 + 0 * dts + 0 * e3 + 0 * zp + 0 * u_z1 + 0 = d0u) (h_dm : 40 * d0 + 86 * dts + 43 * e3 + 5 * zp + 0 * u_z1 + 172 = dm) (h_s : 24 * d0 + 55 * dts + 19 * e3 + 3 * zp + 0 * u_z1 + 127 = s) (h_t : 16 * d0 + 31 * dts + 24 * e3 + 2 * zp + 0 * u_z1 + 79 = t) (h_tmS : 16 * d0 + 31 * dts + 24 * e3 + 2 * zp + 0 * u_z1 + 62 = tmS) (h_w : 63 * d0 + 172 * dts + 86 * e3 + 10 * zp + 0 * u_z1 + 344 = w) :
    let D1 := (w : Int) * tmS; let ba := ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w); 4913 * (Wdt : Int) * D1 ≤ 24 * Mt1 * ba := by
  have h := le5_sound d0 dts e3 zp u_z1 hn_Av1_sh1_hat hp_Av1_sh1_hat chk_Av1_sh1_hat
  simp only [hn_Av1_sh1_hat, hp_Av1_sh1_hat, m_Av1_sh1_M0, m_Av1_sh1_Mt1, m_Av1_sh1_Wdt, m_Av1_sh1_d0u, m_Av1_sh1_dm, m_Av1_sh1_s, m_Av1_sh1_t, m_Av1_sh1_tmS, m_Av1_sh1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dts e3 zp u_z1 M0 24 55 19 3 0 110 h_M0, ev_m d0 dts e3 zp u_z1 Mt1 7 55 19 3 0 110 h_Mt1, ev_m d0 dts e3 zp u_z1 Wdt 0 8 4 1 0 23 h_Wdt, ev_m d0 dts e3 zp u_z1 d0u 1 0 0 0 0 0 h_d0u, ev_m d0 dts e3 zp u_z1 dm 40 86 43 5 0 172 h_dm, ev_m d0 dts e3 zp u_z1 s 24 55 19 3 0 127 h_s, ev_m d0 dts e3 zp u_z1 t 16 31 24 2 0 79 h_t, ev_m d0 dts e3 zp u_z1 tmS 16 31 24 2 0 62 h_tmS, ev_m d0 dts e3 zp u_z1 w 63 172 86 10 0 344 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_Av1_sh2_M0 : P5 → P5 := mulLin5 24 55 19 3 0 74
def m_Av1_sh2_Mt1 : P5 → P5 := mulLin5 7 55 19 3 0 74
def m_Av1_sh2_Wdt : P5 → P5 := mulLin5 0 8 4 1 0 19
def m_Av1_sh2_d0u : P5 → P5 := mulLin5 1 0 0 0 0 0
def m_Av1_sh2_dm : P5 → P5 := mulLin5 40 86 43 5 0 129
def m_Av1_sh2_s : P5 → P5 := mulLin5 24 55 19 3 0 91
def m_Av1_sh2_t : P5 → P5 := mulLin5 16 31 24 2 0 72
def m_Av1_sh2_tmS : P5 → P5 := mulLin5 16 31 24 2 0 55
def m_Av1_sh2_w : P5 → P5 := mulLin5 63 172 86 10 0 258

def hn_Av1_sh2_bat : P5 := (add5 (add5 one5 (fsc5 17 (m_Av1_sh2_dm (m_Av1_sh2_s (m_Av1_sh2_w one5))))) (add5 (fsc5 17 (m_Av1_sh2_dm (m_Av1_sh2_t (m_Av1_sh2_w one5)))) (fsc5 17 (m_Av1_sh2_M0 (m_Av1_sh2_d0u (m_Av1_sh2_t (m_Av1_sh2_w one5)))))))
def hp_Av1_sh2_bat : P5 := (add5 (add5 (fsc5 289 (m_Av1_sh2_dm (m_Av1_sh2_w one5))) (fsc5 289 (m_Av1_sh2_M0 (m_Av1_sh2_d0u (m_Av1_sh2_w one5))))) (m_Av1_sh2_dm (m_Av1_sh2_dm (m_Av1_sh2_s (m_Av1_sh2_t one5)))))
theorem chk_Av1_sh2_bat : le5 hn_Av1_sh2_bat hp_Av1_sh2_bat = true := by rfl
def hn_Av1_sh2_hat : P5 := (add5 (add5 (fsc5 4913 (m_Av1_sh2_Wdt (m_Av1_sh2_tmS (m_Av1_sh2_w one5)))) (fsc5 408 (m_Av1_sh2_Mt1 (m_Av1_sh2_dm (m_Av1_sh2_s (m_Av1_sh2_w one5)))))) (add5 (fsc5 408 (m_Av1_sh2_Mt1 (m_Av1_sh2_dm (m_Av1_sh2_t (m_Av1_sh2_w one5))))) (fsc5 408 (m_Av1_sh2_M0 (m_Av1_sh2_Mt1 (m_Av1_sh2_d0u (m_Av1_sh2_t (m_Av1_sh2_w one5))))))))
def hp_Av1_sh2_hat : P5 := (add5 (add5 (fsc5 6936 (m_Av1_sh2_Mt1 (m_Av1_sh2_dm (m_Av1_sh2_w one5)))) (fsc5 6936 (m_Av1_sh2_M0 (m_Av1_sh2_Mt1 (m_Av1_sh2_d0u (m_Av1_sh2_w one5)))))) (fsc5 24 (m_Av1_sh2_Mt1 (m_Av1_sh2_dm (m_Av1_sh2_dm (m_Av1_sh2_s (m_Av1_sh2_t one5)))))))
theorem chk_Av1_sh2_hat : le5 hn_Av1_sh2_hat hp_Av1_sh2_hat = true := by rfl

theorem cert_Av1_sh2_bat (d0 : Nat) (dt : Nat) (e3s : Nat) (zp : Nat) (u_z1 : Nat) (M0 : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 55 * dt + 19 * e3s + 3 * zp + 0 * u_z1 + 74 = M0) (h_d0u : 1 * d0 + 0 * dt + 0 * e3s + 0 * zp + 0 * u_z1 + 0 = d0u) (h_dm : 40 * d0 + 86 * dt + 43 * e3s + 5 * zp + 0 * u_z1 + 129 = dm) (h_s : 24 * d0 + 55 * dt + 19 * e3s + 3 * zp + 0 * u_z1 + 91 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3s + 2 * zp + 0 * u_z1 + 72 = t) (h_w : 63 * d0 + 172 * dt + 86 * e3s + 10 * zp + 0 * u_z1 + 258 = w) :
    1 ≤ ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w) := by
  have h := le5_sound d0 dt e3s zp u_z1 hn_Av1_sh2_bat hp_Av1_sh2_bat chk_Av1_sh2_bat
  simp only [hn_Av1_sh2_bat, hp_Av1_sh2_bat, m_Av1_sh2_M0, m_Av1_sh2_d0u, m_Av1_sh2_dm, m_Av1_sh2_s, m_Av1_sh2_t, m_Av1_sh2_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3s zp u_z1 M0 24 55 19 3 0 74 h_M0, ev_m d0 dt e3s zp u_z1 d0u 1 0 0 0 0 0 h_d0u, ev_m d0 dt e3s zp u_z1 dm 40 86 43 5 0 129 h_dm, ev_m d0 dt e3s zp u_z1 s 24 55 19 3 0 91 h_s, ev_m d0 dt e3s zp u_z1 t 16 31 24 2 0 72 h_t, ev_m d0 dt e3s zp u_z1 w 63 172 86 10 0 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_sh2_hat (d0 : Nat) (dt : Nat) (e3s : Nat) (zp : Nat) (u_z1 : Nat) (M0 : Nat) (Mt1 : Nat) (Wdt : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (w : Nat) (h_M0 : 24 * d0 + 55 * dt + 19 * e3s + 3 * zp + 0 * u_z1 + 74 = M0) (h_Mt1 : 7 * d0 + 55 * dt + 19 * e3s + 3 * zp + 0 * u_z1 + 74 = Mt1) (h_Wdt : 0 * d0 + 8 * dt + 4 * e3s + 1 * zp + 0 * u_z1 + 19 = Wdt) (h_d0u : 1 * d0 + 0 * dt + 0 * e3s + 0 * zp + 0 * u_z1 + 0 = d0u) (h_dm : 40 * d0 + 86 * dt + 43 * e3s + 5 * zp + 0 * u_z1 + 129 = dm) (h_s : 24 * d0 + 55 * dt + 19 * e3s + 3 * zp + 0 * u_z1 + 91 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3s + 2 * zp + 0 * u_z1 + 72 = t) (h_tmS : 16 * d0 + 31 * dt + 24 * e3s + 2 * zp + 0 * u_z1 + 55 = tmS) (h_w : 63 * d0 + 172 * dt + 86 * e3s + 10 * zp + 0 * u_z1 + 258 = w) :
    let D1 := (w : Int) * tmS; let ba := ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w); 4913 * (Wdt : Int) * D1 ≤ 24 * Mt1 * ba := by
  have h := le5_sound d0 dt e3s zp u_z1 hn_Av1_sh2_hat hp_Av1_sh2_hat chk_Av1_sh2_hat
  simp only [hn_Av1_sh2_hat, hp_Av1_sh2_hat, m_Av1_sh2_M0, m_Av1_sh2_Mt1, m_Av1_sh2_Wdt, m_Av1_sh2_d0u, m_Av1_sh2_dm, m_Av1_sh2_s, m_Av1_sh2_t, m_Av1_sh2_tmS, m_Av1_sh2_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3s zp u_z1 M0 24 55 19 3 0 74 h_M0, ev_m d0 dt e3s zp u_z1 Mt1 7 55 19 3 0 74 h_Mt1, ev_m d0 dt e3s zp u_z1 Wdt 0 8 4 1 0 19 h_Wdt, ev_m d0 dt e3s zp u_z1 d0u 1 0 0 0 0 0 h_d0u, ev_m d0 dt e3s zp u_z1 dm 40 86 43 5 0 129 h_dm, ev_m d0 dt e3s zp u_z1 s 24 55 19 3 0 91 h_s, ev_m d0 dt e3s zp u_z1 t 16 31 24 2 0 72 h_t, ev_m d0 dt e3s zp u_z1 tmS 16 31 24 2 0 55 h_tmS, ev_m d0 dt e3s zp u_z1 w 63 172 86 10 0 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_Av1_sh3_M0 : P5 → P5 := mulLin5 24 55 19 3 0 58
def m_Av1_sh3_Mt1 : P5 → P5 := mulLin5 7 55 19 3 0 58
def m_Av1_sh3_Wdt : P5 → P5 := mulLin5 0 8 4 1 0 16
def m_Av1_sh3_d0u : P5 → P5 := mulLin5 1 0 0 0 0 0
def m_Av1_sh3_dm : P5 → P5 := mulLin5 40 86 43 5 0 91
def m_Av1_sh3_s : P5 → P5 := mulLin5 24 55 19 3 0 75
def m_Av1_sh3_t : P5 → P5 := mulLin5 16 31 24 2 0 50
def m_Av1_sh3_tmS : P5 → P5 := mulLin5 16 31 24 2 0 33
def m_Av1_sh3_w : P5 → P5 := mulLin5 63 172 86 10 0 182

def hn_Av1_sh3_bat : P5 := (add5 (add5 one5 (fsc5 17 (m_Av1_sh3_dm (m_Av1_sh3_s (m_Av1_sh3_w one5))))) (add5 (fsc5 17 (m_Av1_sh3_dm (m_Av1_sh3_t (m_Av1_sh3_w one5)))) (fsc5 17 (m_Av1_sh3_M0 (m_Av1_sh3_d0u (m_Av1_sh3_t (m_Av1_sh3_w one5)))))))
def hp_Av1_sh3_bat : P5 := (add5 (add5 (fsc5 289 (m_Av1_sh3_dm (m_Av1_sh3_w one5))) (fsc5 289 (m_Av1_sh3_M0 (m_Av1_sh3_d0u (m_Av1_sh3_w one5))))) (m_Av1_sh3_dm (m_Av1_sh3_dm (m_Av1_sh3_s (m_Av1_sh3_t one5)))))
theorem chk_Av1_sh3_bat : le5 hn_Av1_sh3_bat hp_Av1_sh3_bat = true := by rfl
def hn_Av1_sh3_hat : P5 := (add5 (add5 (fsc5 4913 (m_Av1_sh3_Wdt (m_Av1_sh3_tmS (m_Av1_sh3_w one5)))) (fsc5 408 (m_Av1_sh3_Mt1 (m_Av1_sh3_dm (m_Av1_sh3_s (m_Av1_sh3_w one5)))))) (add5 (fsc5 408 (m_Av1_sh3_Mt1 (m_Av1_sh3_dm (m_Av1_sh3_t (m_Av1_sh3_w one5))))) (fsc5 408 (m_Av1_sh3_M0 (m_Av1_sh3_Mt1 (m_Av1_sh3_d0u (m_Av1_sh3_t (m_Av1_sh3_w one5))))))))
def hp_Av1_sh3_hat : P5 := (add5 (add5 (fsc5 6936 (m_Av1_sh3_Mt1 (m_Av1_sh3_dm (m_Av1_sh3_w one5)))) (fsc5 6936 (m_Av1_sh3_M0 (m_Av1_sh3_Mt1 (m_Av1_sh3_d0u (m_Av1_sh3_w one5)))))) (fsc5 24 (m_Av1_sh3_Mt1 (m_Av1_sh3_dm (m_Av1_sh3_dm (m_Av1_sh3_s (m_Av1_sh3_t one5)))))))
theorem chk_Av1_sh3_hat : le5 hn_Av1_sh3_hat hp_Av1_sh3_hat = true := by rfl

theorem cert_Av1_sh3_bat (d0 : Nat) (dt : Nat) (e3 : Nat) (zps : Nat) (u_z1 : Nat) (M0 : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 55 * dt + 19 * e3 + 3 * zps + 0 * u_z1 + 58 = M0) (h_d0u : 1 * d0 + 0 * dt + 0 * e3 + 0 * zps + 0 * u_z1 + 0 = d0u) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zps + 0 * u_z1 + 91 = dm) (h_s : 24 * d0 + 55 * dt + 19 * e3 + 3 * zps + 0 * u_z1 + 75 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zps + 0 * u_z1 + 50 = t) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zps + 0 * u_z1 + 182 = w) :
    1 ≤ ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w) := by
  have h := le5_sound d0 dt e3 zps u_z1 hn_Av1_sh3_bat hp_Av1_sh3_bat chk_Av1_sh3_bat
  simp only [hn_Av1_sh3_bat, hp_Av1_sh3_bat, m_Av1_sh3_M0, m_Av1_sh3_d0u, m_Av1_sh3_dm, m_Av1_sh3_s, m_Av1_sh3_t, m_Av1_sh3_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zps u_z1 M0 24 55 19 3 0 58 h_M0, ev_m d0 dt e3 zps u_z1 d0u 1 0 0 0 0 0 h_d0u, ev_m d0 dt e3 zps u_z1 dm 40 86 43 5 0 91 h_dm, ev_m d0 dt e3 zps u_z1 s 24 55 19 3 0 75 h_s, ev_m d0 dt e3 zps u_z1 t 16 31 24 2 0 50 h_t, ev_m d0 dt e3 zps u_z1 w 63 172 86 10 0 182 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_Av1_sh3_hat (d0 : Nat) (dt : Nat) (e3 : Nat) (zps : Nat) (u_z1 : Nat) (M0 : Nat) (Mt1 : Nat) (Wdt : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (w : Nat) (h_M0 : 24 * d0 + 55 * dt + 19 * e3 + 3 * zps + 0 * u_z1 + 58 = M0) (h_Mt1 : 7 * d0 + 55 * dt + 19 * e3 + 3 * zps + 0 * u_z1 + 58 = Mt1) (h_Wdt : 0 * d0 + 8 * dt + 4 * e3 + 1 * zps + 0 * u_z1 + 16 = Wdt) (h_d0u : 1 * d0 + 0 * dt + 0 * e3 + 0 * zps + 0 * u_z1 + 0 = d0u) (h_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zps + 0 * u_z1 + 91 = dm) (h_s : 24 * d0 + 55 * dt + 19 * e3 + 3 * zps + 0 * u_z1 + 75 = s) (h_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zps + 0 * u_z1 + 50 = t) (h_tmS : 16 * d0 + 31 * dt + 24 * e3 + 2 * zps + 0 * u_z1 + 33 = tmS) (h_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zps + 0 * u_z1 + 182 = w) :
    let D1 := (w : Int) * tmS; let ba := ((s : Int) * dm * dm - 17 * (dm + M0 * d0u) * w) * t - (17 * s * dm * w - 289 * (dm + M0 * d0u) * w); 4913 * (Wdt : Int) * D1 ≤ 24 * Mt1 * ba := by
  have h := le5_sound d0 dt e3 zps u_z1 hn_Av1_sh3_hat hp_Av1_sh3_hat chk_Av1_sh3_hat
  simp only [hn_Av1_sh3_hat, hp_Av1_sh3_hat, m_Av1_sh3_M0, m_Av1_sh3_Mt1, m_Av1_sh3_Wdt, m_Av1_sh3_d0u, m_Av1_sh3_dm, m_Av1_sh3_s, m_Av1_sh3_t, m_Av1_sh3_tmS, m_Av1_sh3_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 dt e3 zps u_z1 M0 24 55 19 3 0 58 h_M0, ev_m d0 dt e3 zps u_z1 Mt1 7 55 19 3 0 58 h_Mt1, ev_m d0 dt e3 zps u_z1 Wdt 0 8 4 1 0 16 h_Wdt, ev_m d0 dt e3 zps u_z1 d0u 1 0 0 0 0 0 h_d0u, ev_m d0 dt e3 zps u_z1 dm 40 86 43 5 0 91 h_dm, ev_m d0 dt e3 zps u_z1 s 24 55 19 3 0 75 h_s, ev_m d0 dt e3 zps u_z1 t 16 31 24 2 0 50 h_t, ev_m d0 dt e3 zps u_z1 tmS 16 31 24 2 0 33 h_tmS, ev_m d0 dt e3 zps u_z1 w 63 172 86 10 0 182 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_A_M : P5 → P5 := mulLin5 23 43 86 43 5 129
def m_A_M0 : P5 → P5 := mulLin5 24 19 55 19 3 74
def m_A_Mt : P5 → P5 := mulLin5 7 19 55 19 3 57
def m_A_Mt1 : P5 → P5 := mulLin5 7 19 55 19 3 74
def m_A_WL : P5 → P5 := mulLin5 4 3 0 6 2 26
def m_A_WLdt : P5 → P5 := mulLin5 4 3 8 6 2 38
def m_A_WR : P5 → P5 := mulLin5 0 1 0 4 1 2
def m_A_WRdt : P5 → P5 := mulLin5 0 1 4 4 1 8
def m_A_Y : P5 → P5 := mulLin5 24 19 55 19 3 91
def m_A_d0u : P5 → P5 := mulLin5 1 0 0 0 0 0
def m_A_dm : P5 → P5 := mulLin5 40 43 86 43 5 129
def m_A_r1 : P5 → P5 := mulLin5 1 1 0 0 0 2
def m_A_s : P5 → P5 := mulLin5 24 36 55 19 3 108
def m_A_sMA : P5 → P5 := mulLin5 48 55 110 38 6 182
def m_A_t : P5 → P5 := mulLin5 16 24 31 24 2 72
def m_A_tmS : P5 → P5 := mulLin5 16 24 31 24 2 55
def m_A_vA : P5 → P5 := mulLin5 0 1 0 0 0 2
def m_A_w : P5 → P5 := mulLin5 63 86 172 86 10 258

def hn_A_wlt : P5 := (add5 one5 (fsc5 17 (m_A_w one5)))
def hp_A_wlt : P5 := (add5 (fsc5 34 (m_A_dm one5)) (m_A_Mt (m_A_dm one5)))
theorem chk_A_wlt : le5 hn_A_wlt hp_A_wlt = true := by rfl
def hn_A_Mj_gt_w : P5 := (add5 one5 (fsc5 17 (m_A_s (m_A_w one5))))
def hp_A_Mj_gt_w : P5 := (m_A_M (m_A_M0 (m_A_t one5)))
theorem chk_A_Mj_gt_w : le5 hn_A_Mj_gt_w hp_A_Mj_gt_w = true := by rfl
def hn_A_D1t : P5 := one5
def hp_A_D1t : P5 := (m_A_tmS (m_A_w one5))
theorem chk_A_D1t : le5 hn_A_D1t hp_A_D1t = true := by rfl
def hn_A_S1t : P5 := (add5 one5 (fsc5 17 (m_A_w one5)))
def hp_A_S1t : P5 := (fsc5 2 (m_A_dm (m_A_t one5)))
theorem chk_A_S1t : le5 hn_A_S1t hp_A_S1t = true := by rfl
def hn_A_bqt : P5 := (add5 (add5 one5 (fsc5 17 (m_A_dm (m_A_w one5)))) (fsc5 17 (m_A_r1 (m_A_t (m_A_w one5)))))
def hp_A_bqt : P5 := (add5 (fsc5 289 (m_A_r1 (m_A_w one5))) (m_A_dm (m_A_dm (m_A_t one5))))
theorem chk_A_bqt : le5 hn_A_bqt hp_A_bqt = true := by rfl
def hn_A_tailt : P5 := (add5 (fsc5 17 (m_A_s (m_A_w one5))) (fsc5 17 (m_A_tmS (m_A_vA (m_A_w one5)))))
def hp_A_tailt : P5 := (fsc5 2 (m_A_dm (m_A_s (m_A_t one5))))
theorem chk_A_tailt : le5 hn_A_tailt hp_A_tailt = true := by rfl
def hn_A_BrL_D1 : P5 := (add5 one5 (fsc5 17 (m_A_s (m_A_w one5))))
def hp_A_BrL_D1 : P5 := (m_A_Y (m_A_t (m_A_w one5)))
theorem chk_A_BrL_D1 : le5 hn_A_BrL_D1 hp_A_BrL_D1 = true := by rfl
def hn_A_BrL_S1 : P5 := (add5 one5 (fsc5 17 (m_A_s (m_A_w one5))))
def hp_A_BrL_S1 : P5 := (fsc5 2 (m_A_Y (m_A_dm (m_A_t one5))))
theorem chk_A_BrL_S1 : le5 hn_A_BrL_S1 hp_A_BrL_S1 = true := by rfl
def hn_A_BrL_wj : P5 := (fsc5 17 (m_A_s (m_A_w one5)))
def hp_A_BrL_wj : P5 := (m_A_Y (m_A_dm (m_A_t one5)))
theorem chk_A_BrL_wj : le5 hn_A_BrL_wj hp_A_BrL_wj = true := by rfl
def hn_A_BrL_bqlo : P5 := (add5 (add5 one5 (fsc5 17 (m_A_dm (m_A_s (m_A_w one5))))) (fsc5 17 (m_A_Y (m_A_r1 (m_A_t (m_A_w one5))))))
def hp_A_BrL_bqlo : P5 := (add5 (fsc5 289 (m_A_r1 (m_A_s (m_A_w one5)))) (m_A_Y (m_A_dm (m_A_dm (m_A_t one5)))))
theorem chk_A_BrL_bqlo : le5 hn_A_BrL_bqlo hp_A_BrL_bqlo = true := by rfl
def hn_A_BrL_taillo : P5 := (add5 (fsc5 17 (m_A_s (m_A_s (m_A_w one5)))) (fsc5 17 (m_A_Y (m_A_t (m_A_vA (m_A_w one5))))))
def hp_A_BrL_taillo : P5 := (add5 (fsc5 289 (m_A_s (m_A_vA (m_A_w one5)))) (fsc5 2 (m_A_Y (m_A_dm (m_A_s (m_A_t one5))))))
theorem chk_A_BrL_taillo : le5 hn_A_BrL_taillo hp_A_BrL_taillo = true := by rfl
def hn_A_BrL_gt : P5 := (add5 (add5 (fsc5 136 (m_A_M0 (m_A_vA (m_A_w one5)))) (fsc5 17 (m_A_WL (m_A_sMA (m_A_w one5))))) (fsc5 12 (m_A_t (m_A_tmS (m_A_vA (m_A_w one5))))))
def hp_A_BrL_gt : P5 := (add5 (fsc5 16 (m_A_M0 (m_A_dm (m_A_t (m_A_vA one5))))) (fsc5 2 (m_A_WL (m_A_dm (m_A_sMA (m_A_t one5))))))
theorem chk_A_BrL_gt : le5 hn_A_BrL_gt hp_A_BrL_gt = true := by rfl
def hn_A_BrL_glo : P5 := (add5 (add5 (fsc5 136 (m_A_M0 (m_A_s (m_A_s (m_A_vA (m_A_w one5)))))) (fsc5 17 (m_A_WL (m_A_s (m_A_s (m_A_sMA (m_A_w one5))))))) (fsc5 12 (m_A_Y (m_A_Y (m_A_t (m_A_t (m_A_vA (m_A_w one5))))))))
def hp_A_BrL_glo : P5 := (add5 (add5 (fsc5 204 (m_A_Y (m_A_s (m_A_t (m_A_vA (m_A_w one5)))))) (fsc5 16 (m_A_M0 (m_A_Y (m_A_dm (m_A_s (m_A_t (m_A_vA one5)))))))) (fsc5 2 (m_A_WL (m_A_Y (m_A_dm (m_A_s (m_A_sMA (m_A_t one5))))))))
theorem chk_A_BrL_glo : le5 hn_A_BrL_glo hp_A_BrL_glo = true := by rfl
def hn_A_BrL_hqt : P5 := (add5 (add5 (fsc5 408 (m_A_Mt1 (m_A_dm (m_A_sMA (m_A_w one5))))) (fsc5 408 (m_A_Mt1 (m_A_r1 (m_A_sMA (m_A_t (m_A_w one5))))))) (fsc5 4913 (m_A_WLdt (m_A_tmS (m_A_vA (m_A_vA (m_A_w one5)))))))
def hp_A_BrL_hqt : P5 := (add5 (fsc5 6936 (m_A_Mt1 (m_A_r1 (m_A_sMA (m_A_w one5))))) (fsc5 24 (m_A_Mt1 (m_A_dm (m_A_dm (m_A_sMA (m_A_t one5)))))))
theorem chk_A_BrL_hqt : le5 hn_A_BrL_hqt hp_A_BrL_hqt = true := by rfl
def hn_A_BrL_hqlo : P5 := (add5 (add5 (fsc5 408 (m_A_Mt1 (m_A_dm (m_A_s (m_A_sMA (m_A_w one5)))))) (fsc5 408 (m_A_Mt1 (m_A_Y (m_A_r1 (m_A_sMA (m_A_t (m_A_w one5)))))))) (fsc5 4913 (m_A_WLdt (m_A_Y (m_A_t (m_A_vA (m_A_vA (m_A_w one5))))))))
def hp_A_BrL_hqlo : P5 := (add5 (add5 (fsc5 6936 (m_A_Mt1 (m_A_r1 (m_A_s (m_A_sMA (m_A_w one5)))))) (fsc5 83521 (m_A_WLdt (m_A_s (m_A_vA (m_A_vA (m_A_w one5))))))) (fsc5 24 (m_A_Mt1 (m_A_Y (m_A_dm (m_A_dm (m_A_sMA (m_A_t one5))))))))
theorem chk_A_BrL_hqlo : le5 hn_A_BrL_hqlo hp_A_BrL_hqlo = true := by rfl
def hn_A_BrL_baLt : P5 := (add5 (add5 one5 (fsc5 17 (m_A_dm (m_A_sMA (m_A_w one5))))) (add5 (fsc5 34 (m_A_M0 (m_A_d0u (m_A_t (m_A_w one5))))) (fsc5 17 (m_A_dm (m_A_t (m_A_vA (m_A_w one5)))))))
def hp_A_BrL_baLt : P5 := (add5 (add5 (fsc5 578 (m_A_M0 (m_A_d0u (m_A_w one5)))) (fsc5 289 (m_A_dm (m_A_vA (m_A_w one5))))) (m_A_dm (m_A_dm (m_A_sMA (m_A_t one5)))))
theorem chk_A_BrL_baLt : le5 hn_A_BrL_baLt hp_A_BrL_baLt = true := by rfl
def hn_A_BrL_baLlo : P5 := (add5 (add5 one5 (fsc5 17 (m_A_dm (m_A_s (m_A_sMA (m_A_w one5)))))) (add5 (fsc5 34 (m_A_M0 (m_A_Y (m_A_d0u (m_A_t (m_A_w one5)))))) (fsc5 17 (m_A_Y (m_A_dm (m_A_t (m_A_vA (m_A_w one5))))))))
def hp_A_BrL_baLlo : P5 := (add5 (add5 (fsc5 578 (m_A_M0 (m_A_d0u (m_A_s (m_A_w one5))))) (fsc5 289 (m_A_dm (m_A_s (m_A_vA (m_A_w one5)))))) (m_A_Y (m_A_dm (m_A_dm (m_A_sMA (m_A_t one5))))))
theorem chk_A_BrL_baLlo : le5 hn_A_BrL_baLlo hp_A_BrL_baLlo = true := by rfl
def hn_A_BrL_haLt : P5 := (add5 (add5 (fsc5 408 (m_A_Mt1 (m_A_dm (m_A_sMA (m_A_w one5))))) (fsc5 816 (m_A_M0 (m_A_Mt1 (m_A_d0u (m_A_t (m_A_w one5))))))) (add5 (fsc5 408 (m_A_Mt1 (m_A_dm (m_A_t (m_A_vA (m_A_w one5)))))) (fsc5 4913 (m_A_WLdt (m_A_tmS (m_A_vA (m_A_vA (m_A_w one5))))))))
def hp_A_BrL_haLt : P5 := (add5 (add5 (fsc5 13872 (m_A_M0 (m_A_Mt1 (m_A_d0u (m_A_w one5))))) (fsc5 6936 (m_A_Mt1 (m_A_dm (m_A_vA (m_A_w one5)))))) (fsc5 24 (m_A_Mt1 (m_A_dm (m_A_dm (m_A_sMA (m_A_t one5)))))))
theorem chk_A_BrL_haLt : le5 hn_A_BrL_haLt hp_A_BrL_haLt = true := by rfl
def hn_A_BrL_haLlo : P5 := (add5 (add5 (fsc5 408 (m_A_Mt1 (m_A_dm (m_A_s (m_A_sMA (m_A_w one5)))))) (fsc5 816 (m_A_M0 (m_A_Mt1 (m_A_Y (m_A_d0u (m_A_t (m_A_w one5)))))))) (add5 (fsc5 408 (m_A_Mt1 (m_A_Y (m_A_dm (m_A_t (m_A_vA (m_A_w one5))))))) (fsc5 4913 (m_A_WLdt (m_A_Y (m_A_t (m_A_vA (m_A_vA (m_A_w one5)))))))))
def hp_A_BrL_haLlo : P5 := (add5 (add5 (fsc5 13872 (m_A_M0 (m_A_Mt1 (m_A_d0u (m_A_s (m_A_w one5)))))) (fsc5 6936 (m_A_Mt1 (m_A_dm (m_A_s (m_A_vA (m_A_w one5))))))) (add5 (fsc5 83521 (m_A_WLdt (m_A_s (m_A_vA (m_A_vA (m_A_w one5)))))) (fsc5 24 (m_A_Mt1 (m_A_Y (m_A_dm (m_A_dm (m_A_sMA (m_A_t one5)))))))))
theorem chk_A_BrL_haLlo : le5 hn_A_BrL_haLlo hp_A_BrL_haLlo = true := by rfl
def hn_A_BrR_D1 : P5 := (add5 one5 (fsc5 34 (m_A_s (m_A_w one5))))
def hp_A_BrR_D1 : P5 := (m_A_sMA (m_A_t (m_A_w one5)))
theorem chk_A_BrR_D1 : le5 hn_A_BrR_D1 hp_A_BrR_D1 = true := by rfl
def hn_A_BrR_S1 : P5 := (add5 one5 (fsc5 34 (m_A_s (m_A_w one5))))
def hp_A_BrR_S1 : P5 := (fsc5 2 (m_A_dm (m_A_sMA (m_A_t one5))))
theorem chk_A_BrR_S1 : le5 hn_A_BrR_S1 hp_A_BrR_S1 = true := by rfl
def hn_A_BrR_wj : P5 := (fsc5 34 (m_A_s (m_A_w one5)))
def hp_A_BrR_wj : P5 := (m_A_dm (m_A_sMA (m_A_t one5)))
theorem chk_A_BrR_wj : le5 hn_A_BrR_wj hp_A_BrR_wj = true := by rfl
def hn_A_BrR_bqlo : P5 := (add5 (add5 one5 (fsc5 34 (m_A_dm (m_A_s (m_A_w one5))))) (fsc5 17 (m_A_r1 (m_A_sMA (m_A_t (m_A_w one5))))))
def hp_A_BrR_bqlo : P5 := (add5 (fsc5 578 (m_A_r1 (m_A_s (m_A_w one5)))) (m_A_dm (m_A_dm (m_A_sMA (m_A_t one5)))))
theorem chk_A_BrR_bqlo : le5 hn_A_BrR_bqlo hp_A_BrR_bqlo = true := by rfl
def hn_A_BrR_taillo : P5 := (add5 (fsc5 34 (m_A_s (m_A_s (m_A_w one5)))) (fsc5 17 (m_A_sMA (m_A_t (m_A_vA (m_A_w one5))))))
def hp_A_BrR_taillo : P5 := (add5 (fsc5 578 (m_A_s (m_A_vA (m_A_w one5)))) (fsc5 2 (m_A_dm (m_A_s (m_A_sMA (m_A_t one5))))))
theorem chk_A_BrR_taillo : le5 hn_A_BrR_taillo hp_A_BrR_taillo = true := by rfl
def hn_A_BrR_gt : P5 := (add5 (add5 (fsc5 17 (m_A_WR (m_A_s (m_A_w one5)))) (fsc5 34 (m_A_sMA (m_A_vA (m_A_w one5))))) (fsc5 6 (m_A_t (m_A_tmS (m_A_vA (m_A_w one5))))))
def hp_A_BrR_gt : P5 := (add5 (fsc5 2 (m_A_WR (m_A_dm (m_A_s (m_A_t one5))))) (fsc5 4 (m_A_dm (m_A_sMA (m_A_t (m_A_vA one5))))))
theorem chk_A_BrR_gt : le5 hn_A_BrR_gt hp_A_BrR_gt = true := by rfl
def hn_A_BrR_glo : P5 := (add5 (add5 (fsc5 68 (m_A_WR (m_A_s (m_A_s (m_A_s (m_A_w one5)))))) (fsc5 136 (m_A_s (m_A_s (m_A_sMA (m_A_vA (m_A_w one5))))))) (fsc5 6 (m_A_sMA (m_A_sMA (m_A_t (m_A_t (m_A_vA (m_A_w one5))))))))
def hp_A_BrR_glo : P5 := (add5 (add5 (fsc5 204 (m_A_s (m_A_sMA (m_A_t (m_A_vA (m_A_w one5)))))) (fsc5 4 (m_A_WR (m_A_dm (m_A_s (m_A_s (m_A_sMA (m_A_t one5)))))))) (fsc5 8 (m_A_dm (m_A_s (m_A_sMA (m_A_sMA (m_A_t (m_A_vA one5))))))))
theorem chk_A_BrR_glo : le5 hn_A_BrR_glo hp_A_BrR_glo = true := by rfl
def hn_A_BrR_hqt : P5 := (add5 (add5 (fsc5 204 (m_A_Mt1 (m_A_dm (m_A_s (m_A_w one5))))) (fsc5 204 (m_A_Mt1 (m_A_r1 (m_A_s (m_A_t (m_A_w one5))))))) (fsc5 4913 (m_A_WRdt (m_A_tmS (m_A_vA (m_A_vA (m_A_w one5)))))))
def hp_A_BrR_hqt : P5 := (add5 (fsc5 3468 (m_A_Mt1 (m_A_r1 (m_A_s (m_A_w one5))))) (fsc5 12 (m_A_Mt1 (m_A_dm (m_A_dm (m_A_s (m_A_t one5)))))))
theorem chk_A_BrR_hqt : le5 hn_A_BrR_hqt hp_A_BrR_hqt = true := by rfl
def hn_A_BrR_hqlo : P5 := (add5 (add5 (fsc5 408 (m_A_Mt1 (m_A_dm (m_A_s (m_A_s (m_A_w one5)))))) (fsc5 204 (m_A_Mt1 (m_A_r1 (m_A_s (m_A_sMA (m_A_t (m_A_w one5)))))))) (fsc5 4913 (m_A_WRdt (m_A_sMA (m_A_t (m_A_vA (m_A_vA (m_A_w one5))))))))
def hp_A_BrR_hqlo : P5 := (add5 (add5 (fsc5 6936 (m_A_Mt1 (m_A_r1 (m_A_s (m_A_s (m_A_w one5)))))) (fsc5 167042 (m_A_WRdt (m_A_s (m_A_vA (m_A_vA (m_A_w one5))))))) (fsc5 12 (m_A_Mt1 (m_A_dm (m_A_dm (m_A_s (m_A_sMA (m_A_t one5))))))))
theorem chk_A_BrR_hqlo : le5 hn_A_BrR_hqlo hp_A_BrR_hqlo = true := by rfl
def hn_A_BrR_ga_t : P5 := (add5 (add5 one5 (fsc5 17 (m_A_M0 (m_A_w one5)))) (m_A_dm (m_A_s (m_A_t one5))))
def hp_A_BrR_ga_t : P5 := (m_A_M0 (m_A_t (m_A_w one5)))
theorem chk_A_BrR_ga_t : le5 hn_A_BrR_ga_t hp_A_BrR_ga_t = true := by rfl
def hn_A_BrR_ha_t : P5 := (add5 (add5 (fsc5 204 (m_A_M (m_A_M0 (m_A_Mt1 (m_A_w one5))))) (fsc5 12 (m_A_M (m_A_Mt1 (m_A_dm (m_A_s (m_A_t one5))))))) (fsc5 4913 (m_A_WRdt (m_A_tmS (m_A_vA (m_A_vA (m_A_w one5)))))))
def hp_A_BrR_ha_t : P5 := (fsc5 12 (m_A_M (m_A_M0 (m_A_Mt1 (m_A_t (m_A_w one5))))))
theorem chk_A_BrR_ha_t : le5 hn_A_BrR_ha_t hp_A_BrR_ha_t = true := by rfl

theorem cert_A_wlt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt : Nat) (dm : Nat) (w : Nat) (h_Mt : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 57 = Mt) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    17 * (w : Int) < ((Mt : Int) + 34) * dm := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_wlt hp_A_wlt chk_A_wlt
  simp only [hn_A_wlt, hp_A_wlt, m_A_Mt, m_A_dm, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Mt 7 19 55 19 3 57 h_Mt, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_Mj_gt_w (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M : Nat) (M0 : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M : 23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = M) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    17 * (s : Int) * w < (M : Int) * t * M0 := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_Mj_gt_w hp_A_Mj_gt_w chk_A_Mj_gt_w
  simp only [hn_A_Mj_gt_w, hp_A_Mj_gt_w, m_A_M, m_A_M0, m_A_s, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M 23 43 86 43 5 129 h_M, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_D1t (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (tmS : Nat) (w : Nat) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ (w : Int) * tmS := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_D1t hp_A_D1t chk_A_D1t
  simp only [hn_A_D1t, hp_A_D1t, m_A_tmS, m_A_w, one5, ev5_c5, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_A_S1t (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (t : Nat) (w : Nat) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ 2 * (dm : Int) * t - 17 * w := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_S1t hp_A_S1t chk_A_S1t
  simp only [hn_A_S1t, hp_A_S1t, m_A_dm, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_bqt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (r1 : Nat) (t : Nat) (w : Nat) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_r1 : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r1) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ ((dm : Int) * dm - 17 * w * r1) * t - (17 * dm * w - 289 * w * r1) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_bqt hp_A_bqt chk_A_bqt
  simp only [hn_A_bqt, hp_A_bqt, m_A_dm, m_A_r1, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp r1 1 1 0 0 0 2 h_r1, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_tailt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vA : Nat) (w : Nat) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    17 * ((w : Int) * tmS) * vA ≤ (s : Int) * (2 * dm * t - 17 * w) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_tailt hp_A_tailt chk_A_tailt
  simp only [hn_A_tailt, hp_A_tailt, m_A_dm, m_A_s, m_A_t, m_A_tmS, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_D1 (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (s : Nat) (t : Nat) (w : Nat) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ (w : Int) * (t * Y) - 17 * w * s := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_D1 hp_A_BrL_D1 chk_A_BrL_D1
  simp only [hn_A_BrL_D1, hp_A_BrL_D1, m_A_Y, m_A_s, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_S1 (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ 2 * (dm : Int) * (t * Y) - 17 * w * s := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_S1 hp_A_BrL_S1 chk_A_BrL_S1
  simp only [hn_A_BrL_S1, hp_A_BrL_S1, m_A_Y, m_A_dm, m_A_s, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_wj (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    17 * (w : Int) * s ≤ t * Y * dm := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_wj hp_A_BrL_wj chk_A_BrL_wj
  simp only [hn_A_BrL_wj, hp_A_BrL_wj, m_A_Y, m_A_dm, m_A_s, m_A_t, m_A_w, one5, ev5_c5, ev5_fsc5, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_bqlo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (dm : Nat) (r1 : Nat) (s : Nat) (t : Nat) (w : Nat) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_r1 : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r1) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ ((dm : Int) * dm - 17 * w * r1) * (t * Y) - (17 * dm * w - 289 * w * r1) * s := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_bqlo hp_A_BrL_bqlo chk_A_BrL_bqlo
  simp only [hn_A_BrL_bqlo, hp_A_BrL_bqlo, m_A_Y, m_A_dm, m_A_r1, m_A_s, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp r1 1 1 0 0 0 2 h_r1, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_taillo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (dm : Nat) (s : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    17 * ((w : Int) * (t * Y) - 17 * w * s) * vA ≤ (s : Int) * (2 * dm * (t * Y) - 17 * w * s) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_taillo hp_A_BrL_taillo chk_A_BrL_taillo
  simp only [hn_A_BrL_taillo, hp_A_BrL_taillo, m_A_Y, m_A_dm, m_A_s, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_gt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (WL : Nat) (dm : Nat) (sMA : Nat) (t : Nat) (tmS : Nat) (vA : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_WL : 4 * d0 + 3 * x1 + 0 * dt + 6 * e3 + 2 * zp + 26 = WL) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * tmS; let S1 := 2 * (dm : Int) * t - 17 * w; 2 * (vA : Int) * (6 * t * D1 - 2 * (2 * M0) * S1) ≤ (sMA : Int) * S1 * WL := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_gt hp_A_BrL_gt chk_A_BrL_gt
  simp only [hn_A_BrL_gt, hp_A_BrL_gt, m_A_M0, m_A_WL, m_A_dm, m_A_sMA, m_A_t, m_A_tmS, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp WL 4 3 0 6 2 26 h_WL, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_glo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (WL : Nat) (Y : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_WL : 4 * d0 + 3 * x1 + 0 * dt + 6 * e3 + 2 * zp + 26 = WL) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * (t * Y) - 17 * w * s; let S1 := 2 * (dm : Int) * (t * Y) - 17 * w * s; 2 * (vA : Int) * (6 * (t * Y) * D1 - 2 * (s : Int) * (2 * M0) * S1) ≤ (s : Int) * sMA * S1 * WL := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_glo hp_A_BrL_glo chk_A_BrL_glo
  simp only [hn_A_BrL_glo, hp_A_BrL_glo, m_A_M0, m_A_WL, m_A_Y, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp WL 4 3 0 6 2 26 h_WL, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_hqt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WLdt : Nat) (dm : Nat) (r1 : Nat) (sMA : Nat) (t : Nat) (tmS : Nat) (vA : Nat) (w : Nat) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = Mt1) (h_WLdt : 4 * d0 + 3 * x1 + 8 * dt + 6 * e3 + 2 * zp + 38 = WLdt) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_r1 : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r1) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * tmS; let bq := ((dm : Int) * dm - 17 * w * r1) * t - (17 * dm * w - 289 * w * r1); 4913 * (vA : Int) * vA * WLdt * D1 ≤ 24 * sMA * Mt1 * bq := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_hqt hp_A_BrL_hqt chk_A_BrL_hqt
  simp only [hn_A_BrL_hqt, hp_A_BrL_hqt, m_A_Mt1, m_A_WLdt, m_A_dm, m_A_r1, m_A_sMA, m_A_t, m_A_tmS, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Mt1 7 19 55 19 3 74 h_Mt1, ev_m d0 x1 dt e3 zp WLdt 4 3 8 6 2 38 h_WLdt, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp r1 1 1 0 0 0 2 h_r1, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_hqlo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WLdt : Nat) (Y : Nat) (dm : Nat) (r1 : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = Mt1) (h_WLdt : 4 * d0 + 3 * x1 + 8 * dt + 6 * e3 + 2 * zp + 38 = WLdt) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_r1 : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r1) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * (t * Y) - 17 * w * s; let bq := ((dm : Int) * dm - 17 * w * r1) * (t * Y) - (17 * dm * w - 289 * w * r1) * s; 4913 * (vA : Int) * vA * WLdt * D1 ≤ 24 * sMA * Mt1 * bq := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_hqlo hp_A_BrL_hqlo chk_A_BrL_hqlo
  simp only [hn_A_BrL_hqlo, hp_A_BrL_hqlo, m_A_Mt1, m_A_WLdt, m_A_Y, m_A_dm, m_A_r1, m_A_s, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Mt1 7 19 55 19 3 74 h_Mt1, ev_m d0 x1 dt e3 zp WLdt 4 3 8 6 2 38 h_WLdt, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp r1 1 1 0 0 0 2 h_r1, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_baLt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (d0u : Nat) (dm : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_d0u : 1 * d0 + 0 * x1 + 0 * dt + 0 * e3 + 0 * zp + 0 = d0u) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ ((sMA : Int) * dm * dm - 17 * (vA * dm + 2 * M0 * d0u) * w) * t - (17 * sMA * dm * w - 289 * (vA * dm + 2 * M0 * d0u) * w) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_baLt hp_A_BrL_baLt chk_A_BrL_baLt
  simp only [hn_A_BrL_baLt, hp_A_BrL_baLt, m_A_M0, m_A_d0u, m_A_dm, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp d0u 1 0 0 0 0 0 h_d0u, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_baLlo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (Y : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_d0u : 1 * d0 + 0 * x1 + 0 * dt + 0 * e3 + 0 * zp + 0 = d0u) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ ((sMA : Int) * dm * dm - 17 * (vA * dm + 2 * M0 * d0u) * w) * (t * Y) - (17 * sMA * dm * w - 289 * (vA * dm + 2 * M0 * d0u) * w) * s := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_baLlo hp_A_BrL_baLlo chk_A_BrL_baLlo
  simp only [hn_A_BrL_baLlo, hp_A_BrL_baLlo, m_A_M0, m_A_Y, m_A_d0u, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp d0u 1 0 0 0 0 0 h_d0u, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_haLt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (Mt1 : Nat) (WLdt : Nat) (d0u : Nat) (dm : Nat) (sMA : Nat) (t : Nat) (tmS : Nat) (vA : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = Mt1) (h_WLdt : 4 * d0 + 3 * x1 + 8 * dt + 6 * e3 + 2 * zp + 38 = WLdt) (h_d0u : 1 * d0 + 0 * x1 + 0 * dt + 0 * e3 + 0 * zp + 0 = d0u) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * tmS; let ba := ((sMA : Int) * dm * dm - 17 * (vA * dm + 2 * M0 * d0u) * w) * t - (17 * sMA * dm * w - 289 * (vA * dm + 2 * M0 * d0u) * w); 4913 * (vA : Int) * vA * WLdt * D1 ≤ 24 * Mt1 * ba := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_haLt hp_A_BrL_haLt chk_A_BrL_haLt
  simp only [hn_A_BrL_haLt, hp_A_BrL_haLt, m_A_M0, m_A_Mt1, m_A_WLdt, m_A_d0u, m_A_dm, m_A_sMA, m_A_t, m_A_tmS, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp Mt1 7 19 55 19 3 74 h_Mt1, ev_m d0 x1 dt e3 zp WLdt 4 3 8 6 2 38 h_WLdt, ev_m d0 x1 dt e3 zp d0u 1 0 0 0 0 0 h_d0u, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrL_haLlo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (Mt1 : Nat) (WLdt : Nat) (Y : Nat) (d0u : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = Mt1) (h_WLdt : 4 * d0 + 3 * x1 + 8 * dt + 6 * e3 + 2 * zp + 38 = WLdt) (h_Y : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = Y) (h_d0u : 1 * d0 + 0 * x1 + 0 * dt + 0 * e3 + 0 * zp + 0 = d0u) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * (t * Y) - 17 * w * s; let ba := ((sMA : Int) * dm * dm - 17 * (vA * dm + 2 * M0 * d0u) * w) * (t * Y) - (17 * sMA * dm * w - 289 * (vA * dm + 2 * M0 * d0u) * w) * s; 4913 * (vA : Int) * vA * WLdt * D1 ≤ 24 * Mt1 * ba := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrL_haLlo hp_A_BrL_haLlo chk_A_BrL_haLlo
  simp only [hn_A_BrL_haLlo, hp_A_BrL_haLlo, m_A_M0, m_A_Mt1, m_A_WLdt, m_A_Y, m_A_d0u, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp Mt1 7 19 55 19 3 74 h_Mt1, ev_m d0 x1 dt e3 zp WLdt 4 3 8 6 2 38 h_WLdt, ev_m d0 x1 dt e3 zp Y 24 19 55 19 3 91 h_Y, ev_m d0 x1 dt e3 zp d0u 1 0 0 0 0 0 h_d0u, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_D1 (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ (w : Int) * (t * sMA) - 17 * w * (2 * s) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_D1 hp_A_BrR_D1 chk_A_BrR_D1
  simp only [hn_A_BrR_D1, hp_A_BrR_D1, m_A_s, m_A_sMA, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_S1 (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ 2 * (dm : Int) * (t * sMA) - 17 * w * (2 * s) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_S1 hp_A_BrR_S1 chk_A_BrR_S1
  simp only [hn_A_BrR_S1, hp_A_BrR_S1, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_wj (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    17 * (w : Int) * (2 * s) ≤ t * sMA * dm := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_wj hp_A_BrR_wj chk_A_BrR_wj
  simp only [hn_A_BrR_wj, hp_A_BrR_wj, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_w, one5, ev5_c5, ev5_fsc5, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_bqlo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (r1 : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_r1 : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r1) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ ((dm : Int) * dm - 17 * w * r1) * (t * sMA) - (17 * dm * w - 289 * w * r1) * (2 * s) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_bqlo hp_A_BrR_bqlo chk_A_BrR_bqlo
  simp only [hn_A_BrR_bqlo, hp_A_BrR_bqlo, m_A_dm, m_A_r1, m_A_s, m_A_sMA, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp r1 1 1 0 0 0 2 h_r1, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_taillo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    17 * ((w : Int) * (t * sMA) - 17 * w * (2 * s)) * vA ≤ (s : Int) * (2 * dm * (t * sMA) - 17 * w * (2 * s)) := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_taillo hp_A_BrR_taillo chk_A_BrR_taillo
  simp only [hn_A_BrR_taillo, hp_A_BrR_taillo, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_gt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (tmS : Nat) (vA : Nat) (w : Nat) (h_WR : 0 * d0 + 1 * x1 + 0 * dt + 4 * e3 + 1 * zp + 2 = WR) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * tmS; let S1 := 2 * (dm : Int) * t - 17 * w; (vA : Int) * (6 * t * D1 - 2 * sMA * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_gt hp_A_BrR_gt chk_A_BrR_gt
  simp only [hn_A_BrR_gt, hp_A_BrR_gt, m_A_WR, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_tmS, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp WR 0 1 0 4 1 2 h_WR, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_glo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_WR : 0 * d0 + 1 * x1 + 0 * dt + 4 * e3 + 1 * zp + 2 = WR) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * (t * sMA) - 17 * w * (2 * s); let S1 := 2 * (dm : Int) * (t * sMA) - 17 * w * (2 * s); (vA : Int) * (6 * (t * sMA) * D1 - 2 * (2 * (s : Int)) * sMA * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_glo hp_A_BrR_glo chk_A_BrR_glo
  simp only [hn_A_BrR_glo, hp_A_BrR_glo, m_A_WR, m_A_dm, m_A_s, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp WR 0 1 0 4 1 2 h_WR, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_hqt (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (r1 : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vA : Nat) (w : Nat) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = Mt1) (h_WRdt : 0 * d0 + 1 * x1 + 4 * dt + 4 * e3 + 1 * zp + 8 = WRdt) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_r1 : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r1) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * tmS; let bq := ((dm : Int) * dm - 17 * w * r1) * t - (17 * dm * w - 289 * w * r1); 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * s * Mt1 * bq := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_hqt hp_A_BrR_hqt chk_A_BrR_hqt
  simp only [hn_A_BrR_hqt, hp_A_BrR_hqt, m_A_Mt1, m_A_WRdt, m_A_dm, m_A_r1, m_A_s, m_A_t, m_A_tmS, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Mt1 7 19 55 19 3 74 h_Mt1, ev_m d0 x1 dt e3 zp WRdt 0 1 4 4 1 8 h_WRdt, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp r1 1 1 0 0 0 2 h_r1, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_hqlo (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (r1 : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = Mt1) (h_WRdt : 0 * d0 + 1 * x1 + 4 * dt + 4 * e3 + 1 * zp + 8 = WRdt) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_r1 : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r1) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * (t * sMA) - 17 * w * (2 * s); let bq := ((dm : Int) * dm - 17 * w * r1) * (t * sMA) - (17 * dm * w - 289 * w * r1) * (2 * s); 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * s * Mt1 * bq := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_hqlo hp_A_BrR_hqlo chk_A_BrR_hqlo
  simp only [hn_A_BrR_hqlo, hp_A_BrR_hqlo, m_A_Mt1, m_A_WRdt, m_A_dm, m_A_r1, m_A_s, m_A_sMA, m_A_t, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp Mt1 7 19 55 19 3 74 h_Mt1, ev_m d0 x1 dt e3 zp WRdt 0 1 4 4 1 8 h_WRdt, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp r1 1 1 0 0 0 2 h_r1, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp sMA 48 55 110 38 6 182 h_sMA, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_ga_t (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    1 ≤ ((M0 : Int) * w - s * dm) * t - 17 * M0 * w := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_ga_t hp_A_BrR_ga_t chk_A_BrR_ga_t
  simp only [hn_A_BrR_ga_t, hp_A_BrR_ga_t, m_A_M0, m_A_dm, m_A_s, m_A_t, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_BrR_ha_t (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M : Nat) (M0 : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vA : Nat) (w : Nat) (h_M : 23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = M) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = M0) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = Mt1) (h_WRdt : 0 * d0 + 1 * x1 + 4 * dt + 4 * e3 + 1 * zp + 8 = WRdt) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = s) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = t) (h_tmS : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = w) :
    let D1 := (w : Int) * tmS; let ga := ((M0 : Int) * w - s * dm) * t - 17 * M0 * w; 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * Mt1 * M * ga := by
  have h := le5_sound d0 x1 dt e3 zp hn_A_BrR_ha_t hp_A_BrR_ha_t chk_A_BrR_ha_t
  simp only [hn_A_BrR_ha_t, hp_A_BrR_ha_t, m_A_M, m_A_M0, m_A_Mt1, m_A_WRdt, m_A_dm, m_A_s, m_A_t, m_A_tmS, m_A_vA, m_A_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zp M 23 43 86 43 5 129 h_M, ev_m d0 x1 dt e3 zp M0 24 19 55 19 3 74 h_M0, ev_m d0 x1 dt e3 zp Mt1 7 19 55 19 3 74 h_Mt1, ev_m d0 x1 dt e3 zp WRdt 0 1 4 4 1 8 h_WRdt, ev_m d0 x1 dt e3 zp dm 40 43 86 43 5 129 h_dm, ev_m d0 x1 dt e3 zp s 24 36 55 19 3 108 h_s, ev_m d0 x1 dt e3 zp t 16 24 31 24 2 72 h_t, ev_m d0 x1 dt e3 zp tmS 16 24 31 24 2 55 h_tmS, ev_m d0 x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zp w 63 86 172 86 10 258 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_A_sh0_M : P5 → P5 := mulLin5 23 43 86 43 5 152
def m_A_sh0_M0 : P5 → P5 := mulLin5 24 19 55 19 3 98
def m_A_sh0_Mt1 : P5 → P5 := mulLin5 7 19 55 19 3 81
def m_A_sh0_WRdt : P5 → P5 := mulLin5 0 1 4 4 1 8
def m_A_sh0_dm : P5 → P5 := mulLin5 40 43 86 43 5 169
def m_A_sh0_s : P5 → P5 := mulLin5 24 36 55 19 3 132
def m_A_sh0_sMA : P5 → P5 := mulLin5 48 55 110 38 6 230
def m_A_sh0_t : P5 → P5 := mulLin5 16 24 31 24 2 88
def m_A_sh0_vA : P5 → P5 := mulLin5 0 1 0 0 0 2
def m_A_sh0_w : P5 → P5 := mulLin5 63 86 172 86 10 321

def hn_A_sh0_ga_loR : P5 := (add5 (add5 one5 (fsc5 34 (m_A_sh0_M0 (m_A_sh0_s (m_A_sh0_w one5))))) (m_A_sh0_dm (m_A_sh0_s (m_A_sh0_sMA (m_A_sh0_t one5)))))
def hp_A_sh0_ga_loR : P5 := (m_A_sh0_M0 (m_A_sh0_sMA (m_A_sh0_t (m_A_sh0_w one5))))
theorem chk_A_sh0_ga_loR : le5 hn_A_sh0_ga_loR hp_A_sh0_ga_loR = true := by rfl
def hn_A_sh0_ha_loR : P5 := (add5 (add5 (fsc5 408 (m_A_sh0_M (m_A_sh0_M0 (m_A_sh0_Mt1 (m_A_sh0_s (m_A_sh0_w one5)))))) (fsc5 12 (m_A_sh0_M (m_A_sh0_Mt1 (m_A_sh0_dm (m_A_sh0_s (m_A_sh0_sMA (m_A_sh0_t one5)))))))) (fsc5 4913 (m_A_sh0_WRdt (m_A_sh0_sMA (m_A_sh0_t (m_A_sh0_vA (m_A_sh0_vA (m_A_sh0_w one5))))))))
def hp_A_sh0_ha_loR : P5 := (add5 (fsc5 167042 (m_A_sh0_WRdt (m_A_sh0_s (m_A_sh0_vA (m_A_sh0_vA (m_A_sh0_w one5)))))) (fsc5 12 (m_A_sh0_M (m_A_sh0_M0 (m_A_sh0_Mt1 (m_A_sh0_sMA (m_A_sh0_t (m_A_sh0_w one5))))))))
theorem chk_A_sh0_ha_loR : le5 hn_A_sh0_ha_loR hp_A_sh0_ha_loR = true := by rfl

theorem cert_A_sh0_ga_loR (d0s : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0s + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 98 = M0) (h_dm : 40 * d0s + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 169 = dm) (h_s : 24 * d0s + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMA : 48 * d0s + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 230 = sMA) (h_t : 16 * d0s + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_w : 63 * d0s + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 321 = w) :
    1 ≤ ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s) := by
  have h := le5_sound d0s x1 dt e3 zp hn_A_sh0_ga_loR hp_A_sh0_ga_loR chk_A_sh0_ga_loR
  simp only [hn_A_sh0_ga_loR, hp_A_sh0_ga_loR, m_A_sh0_M0, m_A_sh0_dm, m_A_sh0_s, m_A_sh0_sMA, m_A_sh0_t, m_A_sh0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0s x1 dt e3 zp M0 24 19 55 19 3 98 h_M0, ev_m d0s x1 dt e3 zp dm 40 43 86 43 5 169 h_dm, ev_m d0s x1 dt e3 zp s 24 36 55 19 3 132 h_s, ev_m d0s x1 dt e3 zp sMA 48 55 110 38 6 230 h_sMA, ev_m d0s x1 dt e3 zp t 16 24 31 24 2 88 h_t, ev_m d0s x1 dt e3 zp w 63 86 172 86 10 321 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_sh0_ha_loR (d0s : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M : Nat) (M0 : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M : 23 * d0s + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 152 = M) (h_M0 : 24 * d0s + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 98 = M0) (h_Mt1 : 7 * d0s + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 81 = Mt1) (h_WRdt : 0 * d0s + 1 * x1 + 4 * dt + 4 * e3 + 1 * zp + 8 = WRdt) (h_dm : 40 * d0s + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 169 = dm) (h_s : 24 * d0s + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMA : 48 * d0s + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 230 = sMA) (h_t : 16 * d0s + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_vA : 0 * d0s + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0s + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 321 = w) :
    let D1 := (w : Int) * (t * sMA) - 17 * w * (2 * s); let ga := ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s); 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * Mt1 * M * ga := by
  have h := le5_sound d0s x1 dt e3 zp hn_A_sh0_ha_loR hp_A_sh0_ha_loR chk_A_sh0_ha_loR
  simp only [hn_A_sh0_ha_loR, hp_A_sh0_ha_loR, m_A_sh0_M, m_A_sh0_M0, m_A_sh0_Mt1, m_A_sh0_WRdt, m_A_sh0_dm, m_A_sh0_s, m_A_sh0_sMA, m_A_sh0_t, m_A_sh0_vA, m_A_sh0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0s x1 dt e3 zp M 23 43 86 43 5 152 h_M, ev_m d0s x1 dt e3 zp M0 24 19 55 19 3 98 h_M0, ev_m d0s x1 dt e3 zp Mt1 7 19 55 19 3 81 h_Mt1, ev_m d0s x1 dt e3 zp WRdt 0 1 4 4 1 8 h_WRdt, ev_m d0s x1 dt e3 zp dm 40 43 86 43 5 169 h_dm, ev_m d0s x1 dt e3 zp s 24 36 55 19 3 132 h_s, ev_m d0s x1 dt e3 zp sMA 48 55 110 38 6 230 h_sMA, ev_m d0s x1 dt e3 zp t 16 24 31 24 2 88 h_t, ev_m d0s x1 dt e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0s x1 dt e3 zp w 63 86 172 86 10 321 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_A_sh1_M : P5 → P5 := mulLin5 23 43 86 43 5 215
def m_A_sh1_M0 : P5 → P5 := mulLin5 24 19 55 19 3 112
def m_A_sh1_Mt1 : P5 → P5 := mulLin5 7 19 55 19 3 112
def m_A_sh1_WRdt : P5 → P5 := mulLin5 0 1 4 4 1 10
def m_A_sh1_dm : P5 → P5 := mulLin5 40 43 86 43 5 215
def m_A_sh1_s : P5 → P5 := mulLin5 24 36 55 19 3 180
def m_A_sh1_sMA : P5 → P5 := mulLin5 48 55 110 38 6 292
def m_A_sh1_t : P5 → P5 := mulLin5 16 24 31 24 2 120
def m_A_sh1_vA : P5 → P5 := mulLin5 0 1 0 0 0 4
def m_A_sh1_w : P5 → P5 := mulLin5 63 86 172 86 10 430

def hn_A_sh1_ga_loR : P5 := (add5 (add5 one5 (fsc5 34 (m_A_sh1_M0 (m_A_sh1_s (m_A_sh1_w one5))))) (m_A_sh1_dm (m_A_sh1_s (m_A_sh1_sMA (m_A_sh1_t one5)))))
def hp_A_sh1_ga_loR : P5 := (m_A_sh1_M0 (m_A_sh1_sMA (m_A_sh1_t (m_A_sh1_w one5))))
theorem chk_A_sh1_ga_loR : le5 hn_A_sh1_ga_loR hp_A_sh1_ga_loR = true := by rfl
def hn_A_sh1_ha_loR : P5 := (add5 (add5 (fsc5 408 (m_A_sh1_M (m_A_sh1_M0 (m_A_sh1_Mt1 (m_A_sh1_s (m_A_sh1_w one5)))))) (fsc5 12 (m_A_sh1_M (m_A_sh1_Mt1 (m_A_sh1_dm (m_A_sh1_s (m_A_sh1_sMA (m_A_sh1_t one5)))))))) (fsc5 4913 (m_A_sh1_WRdt (m_A_sh1_sMA (m_A_sh1_t (m_A_sh1_vA (m_A_sh1_vA (m_A_sh1_w one5))))))))
def hp_A_sh1_ha_loR : P5 := (add5 (fsc5 167042 (m_A_sh1_WRdt (m_A_sh1_s (m_A_sh1_vA (m_A_sh1_vA (m_A_sh1_w one5)))))) (fsc5 12 (m_A_sh1_M (m_A_sh1_M0 (m_A_sh1_Mt1 (m_A_sh1_sMA (m_A_sh1_t (m_A_sh1_w one5))))))))
theorem chk_A_sh1_ha_loR : le5 hn_A_sh1_ha_loR hp_A_sh1_ha_loR = true := by rfl

theorem cert_A_sh1_ga_loR (d0 : Nat) (x1s : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1s + 55 * dt + 19 * e3 + 3 * zp + 112 = M0) (h_dm : 40 * d0 + 43 * x1s + 86 * dt + 43 * e3 + 5 * zp + 215 = dm) (h_s : 24 * d0 + 36 * x1s + 55 * dt + 19 * e3 + 3 * zp + 180 = s) (h_sMA : 48 * d0 + 55 * x1s + 110 * dt + 38 * e3 + 6 * zp + 292 = sMA) (h_t : 16 * d0 + 24 * x1s + 31 * dt + 24 * e3 + 2 * zp + 120 = t) (h_w : 63 * d0 + 86 * x1s + 172 * dt + 86 * e3 + 10 * zp + 430 = w) :
    1 ≤ ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s) := by
  have h := le5_sound d0 x1s dt e3 zp hn_A_sh1_ga_loR hp_A_sh1_ga_loR chk_A_sh1_ga_loR
  simp only [hn_A_sh1_ga_loR, hp_A_sh1_ga_loR, m_A_sh1_M0, m_A_sh1_dm, m_A_sh1_s, m_A_sh1_sMA, m_A_sh1_t, m_A_sh1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1s dt e3 zp M0 24 19 55 19 3 112 h_M0, ev_m d0 x1s dt e3 zp dm 40 43 86 43 5 215 h_dm, ev_m d0 x1s dt e3 zp s 24 36 55 19 3 180 h_s, ev_m d0 x1s dt e3 zp sMA 48 55 110 38 6 292 h_sMA, ev_m d0 x1s dt e3 zp t 16 24 31 24 2 120 h_t, ev_m d0 x1s dt e3 zp w 63 86 172 86 10 430 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_sh1_ha_loR (d0 : Nat) (x1s : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (M : Nat) (M0 : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M : 23 * d0 + 43 * x1s + 86 * dt + 43 * e3 + 5 * zp + 215 = M) (h_M0 : 24 * d0 + 19 * x1s + 55 * dt + 19 * e3 + 3 * zp + 112 = M0) (h_Mt1 : 7 * d0 + 19 * x1s + 55 * dt + 19 * e3 + 3 * zp + 112 = Mt1) (h_WRdt : 0 * d0 + 1 * x1s + 4 * dt + 4 * e3 + 1 * zp + 10 = WRdt) (h_dm : 40 * d0 + 43 * x1s + 86 * dt + 43 * e3 + 5 * zp + 215 = dm) (h_s : 24 * d0 + 36 * x1s + 55 * dt + 19 * e3 + 3 * zp + 180 = s) (h_sMA : 48 * d0 + 55 * x1s + 110 * dt + 38 * e3 + 6 * zp + 292 = sMA) (h_t : 16 * d0 + 24 * x1s + 31 * dt + 24 * e3 + 2 * zp + 120 = t) (h_vA : 0 * d0 + 1 * x1s + 0 * dt + 0 * e3 + 0 * zp + 4 = vA) (h_w : 63 * d0 + 86 * x1s + 172 * dt + 86 * e3 + 10 * zp + 430 = w) :
    let D1 := (w : Int) * (t * sMA) - 17 * w * (2 * s); let ga := ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s); 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * Mt1 * M * ga := by
  have h := le5_sound d0 x1s dt e3 zp hn_A_sh1_ha_loR hp_A_sh1_ha_loR chk_A_sh1_ha_loR
  simp only [hn_A_sh1_ha_loR, hp_A_sh1_ha_loR, m_A_sh1_M, m_A_sh1_M0, m_A_sh1_Mt1, m_A_sh1_WRdt, m_A_sh1_dm, m_A_sh1_s, m_A_sh1_sMA, m_A_sh1_t, m_A_sh1_vA, m_A_sh1_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1s dt e3 zp M 23 43 86 43 5 215 h_M, ev_m d0 x1s dt e3 zp M0 24 19 55 19 3 112 h_M0, ev_m d0 x1s dt e3 zp Mt1 7 19 55 19 3 112 h_Mt1, ev_m d0 x1s dt e3 zp WRdt 0 1 4 4 1 10 h_WRdt, ev_m d0 x1s dt e3 zp dm 40 43 86 43 5 215 h_dm, ev_m d0 x1s dt e3 zp s 24 36 55 19 3 180 h_s, ev_m d0 x1s dt e3 zp sMA 48 55 110 38 6 292 h_sMA, ev_m d0 x1s dt e3 zp t 16 24 31 24 2 120 h_t, ev_m d0 x1s dt e3 zp vA 0 1 0 0 0 4 h_vA, ev_m d0 x1s dt e3 zp w 63 86 172 86 10 430 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_A_sh2_M : P5 → P5 := mulLin5 23 43 86 43 5 215
def m_A_sh2_M0 : P5 → P5 := mulLin5 24 19 55 19 3 129
def m_A_sh2_Mt1 : P5 → P5 := mulLin5 7 19 55 19 3 129
def m_A_sh2_WRdt : P5 → P5 := mulLin5 0 1 4 4 1 12
def m_A_sh2_dm : P5 → P5 := mulLin5 40 43 86 43 5 215
def m_A_sh2_s : P5 → P5 := mulLin5 24 36 55 19 3 163
def m_A_sh2_sMA : P5 → P5 := mulLin5 48 55 110 38 6 292
def m_A_sh2_t : P5 → P5 := mulLin5 16 24 31 24 2 103
def m_A_sh2_vA : P5 → P5 := mulLin5 0 1 0 0 0 2
def m_A_sh2_w : P5 → P5 := mulLin5 63 86 172 86 10 430

def hn_A_sh2_ga_loR : P5 := (add5 (add5 one5 (fsc5 34 (m_A_sh2_M0 (m_A_sh2_s (m_A_sh2_w one5))))) (m_A_sh2_dm (m_A_sh2_s (m_A_sh2_sMA (m_A_sh2_t one5)))))
def hp_A_sh2_ga_loR : P5 := (m_A_sh2_M0 (m_A_sh2_sMA (m_A_sh2_t (m_A_sh2_w one5))))
theorem chk_A_sh2_ga_loR : le5 hn_A_sh2_ga_loR hp_A_sh2_ga_loR = true := by rfl
def hn_A_sh2_ha_loR : P5 := (add5 (add5 (fsc5 408 (m_A_sh2_M (m_A_sh2_M0 (m_A_sh2_Mt1 (m_A_sh2_s (m_A_sh2_w one5)))))) (fsc5 12 (m_A_sh2_M (m_A_sh2_Mt1 (m_A_sh2_dm (m_A_sh2_s (m_A_sh2_sMA (m_A_sh2_t one5)))))))) (fsc5 4913 (m_A_sh2_WRdt (m_A_sh2_sMA (m_A_sh2_t (m_A_sh2_vA (m_A_sh2_vA (m_A_sh2_w one5))))))))
def hp_A_sh2_ha_loR : P5 := (add5 (fsc5 167042 (m_A_sh2_WRdt (m_A_sh2_s (m_A_sh2_vA (m_A_sh2_vA (m_A_sh2_w one5)))))) (fsc5 12 (m_A_sh2_M (m_A_sh2_M0 (m_A_sh2_Mt1 (m_A_sh2_sMA (m_A_sh2_t (m_A_sh2_w one5))))))))
theorem chk_A_sh2_ha_loR : le5 hn_A_sh2_ha_loR hp_A_sh2_ha_loR = true := by rfl

theorem cert_A_sh2_ga_loR (d0 : Nat) (x1 : Nat) (dts : Nat) (e3 : Nat) (zp : Nat) (M0 : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dts + 19 * e3 + 3 * zp + 129 = M0) (h_dm : 40 * d0 + 43 * x1 + 86 * dts + 43 * e3 + 5 * zp + 215 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dts + 19 * e3 + 3 * zp + 163 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dts + 38 * e3 + 6 * zp + 292 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dts + 24 * e3 + 2 * zp + 103 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dts + 86 * e3 + 10 * zp + 430 = w) :
    1 ≤ ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s) := by
  have h := le5_sound d0 x1 dts e3 zp hn_A_sh2_ga_loR hp_A_sh2_ga_loR chk_A_sh2_ga_loR
  simp only [hn_A_sh2_ga_loR, hp_A_sh2_ga_loR, m_A_sh2_M0, m_A_sh2_dm, m_A_sh2_s, m_A_sh2_sMA, m_A_sh2_t, m_A_sh2_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dts e3 zp M0 24 19 55 19 3 129 h_M0, ev_m d0 x1 dts e3 zp dm 40 43 86 43 5 215 h_dm, ev_m d0 x1 dts e3 zp s 24 36 55 19 3 163 h_s, ev_m d0 x1 dts e3 zp sMA 48 55 110 38 6 292 h_sMA, ev_m d0 x1 dts e3 zp t 16 24 31 24 2 103 h_t, ev_m d0 x1 dts e3 zp w 63 86 172 86 10 430 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_sh2_ha_loR (d0 : Nat) (x1 : Nat) (dts : Nat) (e3 : Nat) (zp : Nat) (M : Nat) (M0 : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M : 23 * d0 + 43 * x1 + 86 * dts + 43 * e3 + 5 * zp + 215 = M) (h_M0 : 24 * d0 + 19 * x1 + 55 * dts + 19 * e3 + 3 * zp + 129 = M0) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dts + 19 * e3 + 3 * zp + 129 = Mt1) (h_WRdt : 0 * d0 + 1 * x1 + 4 * dts + 4 * e3 + 1 * zp + 12 = WRdt) (h_dm : 40 * d0 + 43 * x1 + 86 * dts + 43 * e3 + 5 * zp + 215 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dts + 19 * e3 + 3 * zp + 163 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dts + 38 * e3 + 6 * zp + 292 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dts + 24 * e3 + 2 * zp + 103 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dts + 0 * e3 + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dts + 86 * e3 + 10 * zp + 430 = w) :
    let D1 := (w : Int) * (t * sMA) - 17 * w * (2 * s); let ga := ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s); 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * Mt1 * M * ga := by
  have h := le5_sound d0 x1 dts e3 zp hn_A_sh2_ha_loR hp_A_sh2_ha_loR chk_A_sh2_ha_loR
  simp only [hn_A_sh2_ha_loR, hp_A_sh2_ha_loR, m_A_sh2_M, m_A_sh2_M0, m_A_sh2_Mt1, m_A_sh2_WRdt, m_A_sh2_dm, m_A_sh2_s, m_A_sh2_sMA, m_A_sh2_t, m_A_sh2_vA, m_A_sh2_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dts e3 zp M 23 43 86 43 5 215 h_M, ev_m d0 x1 dts e3 zp M0 24 19 55 19 3 129 h_M0, ev_m d0 x1 dts e3 zp Mt1 7 19 55 19 3 129 h_Mt1, ev_m d0 x1 dts e3 zp WRdt 0 1 4 4 1 12 h_WRdt, ev_m d0 x1 dts e3 zp dm 40 43 86 43 5 215 h_dm, ev_m d0 x1 dts e3 zp s 24 36 55 19 3 163 h_s, ev_m d0 x1 dts e3 zp sMA 48 55 110 38 6 292 h_sMA, ev_m d0 x1 dts e3 zp t 16 24 31 24 2 103 h_t, ev_m d0 x1 dts e3 zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dts e3 zp w 63 86 172 86 10 430 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_A_sh3_M : P5 → P5 := mulLin5 23 43 86 43 5 172
def m_A_sh3_M0 : P5 → P5 := mulLin5 24 19 55 19 3 93
def m_A_sh3_Mt1 : P5 → P5 := mulLin5 7 19 55 19 3 93
def m_A_sh3_WRdt : P5 → P5 := mulLin5 0 1 4 4 1 12
def m_A_sh3_dm : P5 → P5 := mulLin5 40 43 86 43 5 172
def m_A_sh3_s : P5 → P5 := mulLin5 24 36 55 19 3 127
def m_A_sh3_sMA : P5 → P5 := mulLin5 48 55 110 38 6 220
def m_A_sh3_t : P5 → P5 := mulLin5 16 24 31 24 2 96
def m_A_sh3_vA : P5 → P5 := mulLin5 0 1 0 0 0 2
def m_A_sh3_w : P5 → P5 := mulLin5 63 86 172 86 10 344

def hn_A_sh3_ga_loR : P5 := (add5 (add5 one5 (fsc5 34 (m_A_sh3_M0 (m_A_sh3_s (m_A_sh3_w one5))))) (m_A_sh3_dm (m_A_sh3_s (m_A_sh3_sMA (m_A_sh3_t one5)))))
def hp_A_sh3_ga_loR : P5 := (m_A_sh3_M0 (m_A_sh3_sMA (m_A_sh3_t (m_A_sh3_w one5))))
theorem chk_A_sh3_ga_loR : le5 hn_A_sh3_ga_loR hp_A_sh3_ga_loR = true := by rfl
def hn_A_sh3_ha_loR : P5 := (add5 (add5 (fsc5 408 (m_A_sh3_M (m_A_sh3_M0 (m_A_sh3_Mt1 (m_A_sh3_s (m_A_sh3_w one5)))))) (fsc5 12 (m_A_sh3_M (m_A_sh3_Mt1 (m_A_sh3_dm (m_A_sh3_s (m_A_sh3_sMA (m_A_sh3_t one5)))))))) (fsc5 4913 (m_A_sh3_WRdt (m_A_sh3_sMA (m_A_sh3_t (m_A_sh3_vA (m_A_sh3_vA (m_A_sh3_w one5))))))))
def hp_A_sh3_ha_loR : P5 := (add5 (fsc5 167042 (m_A_sh3_WRdt (m_A_sh3_s (m_A_sh3_vA (m_A_sh3_vA (m_A_sh3_w one5)))))) (fsc5 12 (m_A_sh3_M (m_A_sh3_M0 (m_A_sh3_Mt1 (m_A_sh3_sMA (m_A_sh3_t (m_A_sh3_w one5))))))))
theorem chk_A_sh3_ha_loR : le5 hn_A_sh3_ha_loR hp_A_sh3_ha_loR = true := by rfl

theorem cert_A_sh3_ga_loR (d0 : Nat) (x1 : Nat) (dt : Nat) (e3s : Nat) (zp : Nat) (M0 : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3s + 3 * zp + 93 = M0) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3s + 5 * zp + 172 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3s + 3 * zp + 127 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3s + 6 * zp + 220 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3s + 2 * zp + 96 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3s + 10 * zp + 344 = w) :
    1 ≤ ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s) := by
  have h := le5_sound d0 x1 dt e3s zp hn_A_sh3_ga_loR hp_A_sh3_ga_loR chk_A_sh3_ga_loR
  simp only [hn_A_sh3_ga_loR, hp_A_sh3_ga_loR, m_A_sh3_M0, m_A_sh3_dm, m_A_sh3_s, m_A_sh3_sMA, m_A_sh3_t, m_A_sh3_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3s zp M0 24 19 55 19 3 93 h_M0, ev_m d0 x1 dt e3s zp dm 40 43 86 43 5 172 h_dm, ev_m d0 x1 dt e3s zp s 24 36 55 19 3 127 h_s, ev_m d0 x1 dt e3s zp sMA 48 55 110 38 6 220 h_sMA, ev_m d0 x1 dt e3s zp t 16 24 31 24 2 96 h_t, ev_m d0 x1 dt e3s zp w 63 86 172 86 10 344 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_sh3_ha_loR (d0 : Nat) (x1 : Nat) (dt : Nat) (e3s : Nat) (zp : Nat) (M : Nat) (M0 : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M : 23 * d0 + 43 * x1 + 86 * dt + 43 * e3s + 5 * zp + 172 = M) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3s + 3 * zp + 93 = M0) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3s + 3 * zp + 93 = Mt1) (h_WRdt : 0 * d0 + 1 * x1 + 4 * dt + 4 * e3s + 1 * zp + 12 = WRdt) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3s + 5 * zp + 172 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3s + 3 * zp + 127 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3s + 6 * zp + 220 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3s + 2 * zp + 96 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3s + 0 * zp + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3s + 10 * zp + 344 = w) :
    let D1 := (w : Int) * (t * sMA) - 17 * w * (2 * s); let ga := ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s); 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * Mt1 * M * ga := by
  have h := le5_sound d0 x1 dt e3s zp hn_A_sh3_ha_loR hp_A_sh3_ha_loR chk_A_sh3_ha_loR
  simp only [hn_A_sh3_ha_loR, hp_A_sh3_ha_loR, m_A_sh3_M, m_A_sh3_M0, m_A_sh3_Mt1, m_A_sh3_WRdt, m_A_sh3_dm, m_A_sh3_s, m_A_sh3_sMA, m_A_sh3_t, m_A_sh3_vA, m_A_sh3_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3s zp M 23 43 86 43 5 172 h_M, ev_m d0 x1 dt e3s zp M0 24 19 55 19 3 93 h_M0, ev_m d0 x1 dt e3s zp Mt1 7 19 55 19 3 93 h_Mt1, ev_m d0 x1 dt e3s zp WRdt 0 1 4 4 1 12 h_WRdt, ev_m d0 x1 dt e3s zp dm 40 43 86 43 5 172 h_dm, ev_m d0 x1 dt e3s zp s 24 36 55 19 3 127 h_s, ev_m d0 x1 dt e3s zp sMA 48 55 110 38 6 220 h_sMA, ev_m d0 x1 dt e3s zp t 16 24 31 24 2 96 h_t, ev_m d0 x1 dt e3s zp vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3s zp w 63 86 172 86 10 344 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_A_sh4_M : P5 → P5 := mulLin5 23 43 86 43 5 144
def m_A_sh4_M0 : P5 → P5 := mulLin5 24 19 55 19 3 83
def m_A_sh4_Mt1 : P5 → P5 := mulLin5 7 19 55 19 3 83
def m_A_sh4_WRdt : P5 → P5 := mulLin5 0 1 4 4 1 11
def m_A_sh4_dm : P5 → P5 := mulLin5 40 43 86 43 5 144
def m_A_sh4_s : P5 → P5 := mulLin5 24 36 55 19 3 117
def m_A_sh4_sMA : P5 → P5 := mulLin5 48 55 110 38 6 200
def m_A_sh4_t : P5 → P5 := mulLin5 16 24 31 24 2 78
def m_A_sh4_vA : P5 → P5 := mulLin5 0 1 0 0 0 2
def m_A_sh4_w : P5 → P5 := mulLin5 63 86 172 86 10 288

def hn_A_sh4_ga_loR : P5 := (add5 (add5 one5 (fsc5 34 (m_A_sh4_M0 (m_A_sh4_s (m_A_sh4_w one5))))) (m_A_sh4_dm (m_A_sh4_s (m_A_sh4_sMA (m_A_sh4_t one5)))))
def hp_A_sh4_ga_loR : P5 := (m_A_sh4_M0 (m_A_sh4_sMA (m_A_sh4_t (m_A_sh4_w one5))))
theorem chk_A_sh4_ga_loR : le5 hn_A_sh4_ga_loR hp_A_sh4_ga_loR = true := by rfl
def hn_A_sh4_ha_loR : P5 := (add5 (add5 (fsc5 408 (m_A_sh4_M (m_A_sh4_M0 (m_A_sh4_Mt1 (m_A_sh4_s (m_A_sh4_w one5)))))) (fsc5 12 (m_A_sh4_M (m_A_sh4_Mt1 (m_A_sh4_dm (m_A_sh4_s (m_A_sh4_sMA (m_A_sh4_t one5)))))))) (fsc5 4913 (m_A_sh4_WRdt (m_A_sh4_sMA (m_A_sh4_t (m_A_sh4_vA (m_A_sh4_vA (m_A_sh4_w one5))))))))
def hp_A_sh4_ha_loR : P5 := (add5 (fsc5 167042 (m_A_sh4_WRdt (m_A_sh4_s (m_A_sh4_vA (m_A_sh4_vA (m_A_sh4_w one5)))))) (fsc5 12 (m_A_sh4_M (m_A_sh4_M0 (m_A_sh4_Mt1 (m_A_sh4_sMA (m_A_sh4_t (m_A_sh4_w one5))))))))
theorem chk_A_sh4_ha_loR : le5 hn_A_sh4_ha_loR hp_A_sh4_ha_loR = true := by rfl

theorem cert_A_sh4_ga_loR (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zps : Nat) (M0 : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (w : Nat) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zps + 83 = M0) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zps + 144 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zps + 117 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zps + 200 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zps + 78 = t) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zps + 288 = w) :
    1 ≤ ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s) := by
  have h := le5_sound d0 x1 dt e3 zps hn_A_sh4_ga_loR hp_A_sh4_ga_loR chk_A_sh4_ga_loR
  simp only [hn_A_sh4_ga_loR, hp_A_sh4_ga_loR, m_A_sh4_M0, m_A_sh4_dm, m_A_sh4_s, m_A_sh4_sMA, m_A_sh4_t, m_A_sh4_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zps M0 24 19 55 19 3 83 h_M0, ev_m d0 x1 dt e3 zps dm 40 43 86 43 5 144 h_dm, ev_m d0 x1 dt e3 zps s 24 36 55 19 3 117 h_s, ev_m d0 x1 dt e3 zps sMA 48 55 110 38 6 200 h_sMA, ev_m d0 x1 dt e3 zps t 16 24 31 24 2 78 h_t, ev_m d0 x1 dt e3 zps w 63 86 172 86 10 288 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_A_sh4_ha_loR (d0 : Nat) (x1 : Nat) (dt : Nat) (e3 : Nat) (zps : Nat) (M : Nat) (M0 : Nat) (Mt1 : Nat) (WRdt : Nat) (dm : Nat) (s : Nat) (sMA : Nat) (t : Nat) (vA : Nat) (w : Nat) (h_M : 23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zps + 144 = M) (h_M0 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zps + 83 = M0) (h_Mt1 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zps + 83 = Mt1) (h_WRdt : 0 * d0 + 1 * x1 + 4 * dt + 4 * e3 + 1 * zps + 11 = WRdt) (h_dm : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zps + 144 = dm) (h_s : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zps + 117 = s) (h_sMA : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zps + 200 = sMA) (h_t : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zps + 78 = t) (h_vA : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zps + 2 = vA) (h_w : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zps + 288 = w) :
    let D1 := (w : Int) * (t * sMA) - 17 * w * (2 * s); let ga := ((M0 : Int) * w - s * dm) * (t * sMA) - 17 * M0 * w * (2 * s); 4913 * (vA : Int) * vA * WRdt * D1 ≤ 12 * Mt1 * M * ga := by
  have h := le5_sound d0 x1 dt e3 zps hn_A_sh4_ha_loR hp_A_sh4_ha_loR chk_A_sh4_ha_loR
  simp only [hn_A_sh4_ha_loR, hp_A_sh4_ha_loR, m_A_sh4_M, m_A_sh4_M0, m_A_sh4_Mt1, m_A_sh4_WRdt, m_A_sh4_dm, m_A_sh4_s, m_A_sh4_sMA, m_A_sh4_t, m_A_sh4_vA, m_A_sh4_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m d0 x1 dt e3 zps M 23 43 86 43 5 144 h_M, ev_m d0 x1 dt e3 zps M0 24 19 55 19 3 83 h_M0, ev_m d0 x1 dt e3 zps Mt1 7 19 55 19 3 83 h_Mt1, ev_m d0 x1 dt e3 zps WRdt 0 1 4 4 1 11 h_WRdt, ev_m d0 x1 dt e3 zps dm 40 43 86 43 5 144 h_dm, ev_m d0 x1 dt e3 zps s 24 36 55 19 3 117 h_s, ev_m d0 x1 dt e3 zps sMA 48 55 110 38 6 200 h_sMA, ev_m d0 x1 dt e3 zps t 16 24 31 24 2 78 h_t, ev_m d0 x1 dt e3 zps vA 0 1 0 0 0 2 h_vA, ev_m d0 x1 dt e3 zps w 63 86 172 86 10 288 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_Mt : P5 → P5 := mulLin5 19 12 55 19 3 69
def m_B0_Mt1 : P5 → P5 := mulLin5 19 12 55 19 3 86
def m_B0_UB : P5 → P5 := mulLin5 1 1 0 0 0 3
def m_B0_WL : P5 → P5 := mulLin5 5 3 2 10 1 10
def m_B0_WLdt : P5 → P5 := mulLin5 5 3 18 10 1 34
def m_B0_Y : P5 → P5 := mulLin5 19 12 55 19 3 103
def m_B0_b2 : P5 → P5 := mulLin5 43 20 86 43 5 149
def m_B0_dm : P5 → P5 := mulLin5 43 3 86 43 5 132
def m_B0_linL : P5 → P5 := mulLin5 30 56 200 100 10 160
def m_B0_s : P5 → P5 := mulLin5 36 12 55 19 3 120
def m_B0_sMB : P5 → P5 := mulLin5 55 24 110 38 6 206
def m_B0_t : P5 → P5 := mulLin5 24 8 31 24 2 80
def m_B0_tmS : P5 → P5 := mulLin5 24 8 31 24 2 63
def m_B0_vB : P5 → P5 := mulLin5 1 0 0 0 0 2
def m_B0_w : P5 → P5 := mulLin5 86 23 172 86 10 281

def hn_B0_wlt : P5 := (add5 one5 (fsc5 17 (m_B0_w one5)))
def hp_B0_wlt : P5 := (add5 (fsc5 34 (m_B0_dm one5)) (m_B0_Mt (m_B0_dm one5)))
theorem chk_B0_wlt : le5 hn_B0_wlt hp_B0_wlt = true := by rfl
def hn_B0_b2pos : P5 := one5
def hp_B0_b2pos : P5 := (m_B0_b2 one5)
theorem chk_B0_b2pos : le5 hn_B0_b2pos hp_B0_b2pos = true := by rfl
def hn_B0_dm_eps : P5 := one5
def hp_B0_dm_eps : P5 := (m_B0_dm one5)
theorem chk_B0_dm_eps : le5 hn_B0_dm_eps hp_B0_dm_eps = true := by rfl
def hn_B0_D1t : P5 := one5
def hp_B0_D1t : P5 := (fsc5 4 (m_B0_b2 (m_B0_tmS one5)))
theorem chk_B0_D1t : le5 hn_B0_D1t hp_B0_D1t = true := by rfl
def hn_B0_S1t : P5 := (add5 one5 (fsc5 68 (m_B0_b2 one5)))
def hp_B0_S1t : P5 := (fsc5 4 (m_B0_dm (m_B0_t one5)))
theorem chk_B0_S1t : le5 hn_B0_S1t hp_B0_S1t = true := by rfl
def hn_B0_bqt : P5 := (add5 (add5 one5 (fsc5 68 (m_B0_b2 (m_B0_dm one5)))) (fsc5 68 (m_B0_b2 (m_B0_t (m_B0_vB one5)))))
def hp_B0_bqt : P5 := (add5 (add5 (fsc5 1156 (m_B0_b2 (m_B0_vB one5))) (m_B0_b2 (m_B0_dm (m_B0_t one5)))) (m_B0_dm (m_B0_dm (m_B0_t one5))))
theorem chk_B0_bqt : le5 hn_B0_bqt hp_B0_bqt = true := by rfl
def hn_B0_bat : P5 := (add5 (add5 one5 (fsc5 68 (m_B0_b2 (m_B0_dm (m_B0_s one5))))) (fsc5 68 (m_B0_b2 (m_B0_dm (m_B0_t (m_B0_vB one5))))))
def hp_B0_bat : P5 := (add5 (add5 (fsc5 1156 (m_B0_b2 (m_B0_dm (m_B0_vB one5)))) (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_t one5))))) (m_B0_dm (m_B0_dm (m_B0_s (m_B0_t one5)))))
theorem chk_B0_bat : le5 hn_B0_bat hp_B0_bat = true := by rfl
def hn_B0_tailt : P5 := (add5 (fsc5 68 (m_B0_b2 (m_B0_s one5))) (fsc5 68 (m_B0_b2 (m_B0_tmS (m_B0_vB one5)))))
def hp_B0_tailt : P5 := (fsc5 4 (m_B0_dm (m_B0_s (m_B0_t one5))))
theorem chk_B0_tailt : le5 hn_B0_tailt hp_B0_tailt = true := by rfl
def hn_B0_BrL_D1 : P5 := (add5 one5 (fsc5 68 (m_B0_b2 (m_B0_s one5))))
def hp_B0_BrL_D1 : P5 := (fsc5 4 (m_B0_Y (m_B0_b2 (m_B0_t one5))))
theorem chk_B0_BrL_D1 : le5 hn_B0_BrL_D1 hp_B0_BrL_D1 = true := by rfl
def hn_B0_BrL_S1 : P5 := (add5 one5 (fsc5 68 (m_B0_b2 (m_B0_s one5))))
def hp_B0_BrL_S1 : P5 := (fsc5 4 (m_B0_Y (m_B0_dm (m_B0_t one5))))
theorem chk_B0_BrL_S1 : le5 hn_B0_BrL_S1 hp_B0_BrL_S1 = true := by rfl
def hn_B0_BrL_wj : P5 := (fsc5 17 (m_B0_s (m_B0_w one5)))
def hp_B0_BrL_wj : P5 := (m_B0_Y (m_B0_dm (m_B0_t one5)))
theorem chk_B0_BrL_wj : le5 hn_B0_BrL_wj hp_B0_BrL_wj = true := by rfl
def hn_B0_BrL_bqlo : P5 := (add5 (add5 one5 (fsc5 68 (m_B0_b2 (m_B0_dm (m_B0_s one5))))) (fsc5 68 (m_B0_Y (m_B0_b2 (m_B0_t (m_B0_vB one5))))))
def hp_B0_BrL_bqlo : P5 := (add5 (add5 (fsc5 1156 (m_B0_b2 (m_B0_s (m_B0_vB one5)))) (m_B0_Y (m_B0_b2 (m_B0_dm (m_B0_t one5))))) (m_B0_Y (m_B0_dm (m_B0_dm (m_B0_t one5)))))
theorem chk_B0_BrL_bqlo : le5 hn_B0_BrL_bqlo hp_B0_BrL_bqlo = true := by rfl
def hn_B0_BrL_balo : P5 := (add5 (add5 one5 (fsc5 68 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_s one5)))))) (fsc5 68 (m_B0_Y (m_B0_b2 (m_B0_dm (m_B0_t (m_B0_vB one5)))))))
def hp_B0_BrL_balo : P5 := (add5 (add5 (fsc5 1156 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_vB one5))))) (m_B0_Y (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_t one5)))))) (m_B0_Y (m_B0_dm (m_B0_dm (m_B0_s (m_B0_t one5))))))
theorem chk_B0_BrL_balo : le5 hn_B0_BrL_balo hp_B0_BrL_balo = true := by rfl
def hn_B0_BrL_taillo : P5 := (add5 (fsc5 68 (m_B0_b2 (m_B0_s (m_B0_s one5)))) (fsc5 68 (m_B0_Y (m_B0_b2 (m_B0_t (m_B0_vB one5))))))
def hp_B0_BrL_taillo : P5 := (add5 (fsc5 1156 (m_B0_b2 (m_B0_s (m_B0_vB one5)))) (fsc5 4 (m_B0_Y (m_B0_dm (m_B0_s (m_B0_t one5))))))
theorem chk_B0_BrL_taillo : le5 hn_B0_BrL_taillo hp_B0_BrL_taillo = true := by rfl
def hn_B0_BrL_gt : P5 := (add5 (add5 (fsc5 1088 (m_B0_Mt1 (m_B0_b2 (m_B0_vB one5)))) (fsc5 68 (m_B0_WL (m_B0_b2 (m_B0_sMB one5))))) (fsc5 96 (m_B0_b2 (m_B0_t (m_B0_tmS (m_B0_vB one5))))))
def hp_B0_BrL_gt : P5 := (add5 (fsc5 64 (m_B0_Mt1 (m_B0_dm (m_B0_t (m_B0_vB one5))))) (fsc5 4 (m_B0_WL (m_B0_dm (m_B0_sMB (m_B0_t one5))))))
theorem chk_B0_BrL_gt : le5 hn_B0_BrL_gt hp_B0_BrL_gt = true := by rfl
def hn_B0_BrL_glo : P5 := (add5 (add5 (fsc5 1088 (m_B0_Mt1 (m_B0_b2 (m_B0_s (m_B0_s (m_B0_vB one5)))))) (fsc5 68 (m_B0_WL (m_B0_b2 (m_B0_s (m_B0_s (m_B0_sMB one5))))))) (fsc5 96 (m_B0_Y (m_B0_Y (m_B0_b2 (m_B0_t (m_B0_t (m_B0_vB one5))))))))
def hp_B0_BrL_glo : P5 := (add5 (add5 (fsc5 1632 (m_B0_Y (m_B0_b2 (m_B0_s (m_B0_t (m_B0_vB one5)))))) (fsc5 64 (m_B0_Mt1 (m_B0_Y (m_B0_dm (m_B0_s (m_B0_t (m_B0_vB one5)))))))) (fsc5 4 (m_B0_WL (m_B0_Y (m_B0_dm (m_B0_s (m_B0_sMB (m_B0_t one5))))))))
theorem chk_B0_BrL_glo : le5 hn_B0_BrL_glo hp_B0_BrL_glo = true := by rfl
def hn_B0_BrL_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_sMB one5))))) (fsc5 3264 (m_B0_Mt1 (m_B0_b2 (m_B0_sMB (m_B0_t (m_B0_vB one5))))))) (fsc5 19652 (m_B0_UB (m_B0_WLdt (m_B0_b2 (m_B0_tmS (m_B0_vB one5)))))))
def hp_B0_BrL_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B0_Mt1 (m_B0_b2 (m_B0_sMB (m_B0_vB one5))))) (fsc5 48 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_sMB (m_B0_t one5))))))) (fsc5 48 (m_B0_Mt1 (m_B0_dm (m_B0_dm (m_B0_sMB (m_B0_t one5)))))))
theorem chk_B0_BrL_hqt : le5 hn_B0_BrL_hqt hp_B0_BrL_hqt = true := by rfl
def hn_B0_BrL_hqlo : P5 := (add5 (add5 (fsc5 3264 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_sMB one5)))))) (fsc5 3264 (m_B0_Mt1 (m_B0_Y (m_B0_b2 (m_B0_sMB (m_B0_t (m_B0_vB one5)))))))) (fsc5 19652 (m_B0_UB (m_B0_WLdt (m_B0_Y (m_B0_b2 (m_B0_t (m_B0_vB one5))))))))
def hp_B0_BrL_hqlo : P5 := (add5 (add5 (fsc5 55488 (m_B0_Mt1 (m_B0_b2 (m_B0_s (m_B0_sMB (m_B0_vB one5)))))) (fsc5 334084 (m_B0_UB (m_B0_WLdt (m_B0_b2 (m_B0_s (m_B0_vB one5))))))) (add5 (fsc5 48 (m_B0_Mt1 (m_B0_Y (m_B0_b2 (m_B0_dm (m_B0_sMB (m_B0_t one5))))))) (fsc5 48 (m_B0_Mt1 (m_B0_Y (m_B0_dm (m_B0_dm (m_B0_sMB (m_B0_t one5)))))))))
theorem chk_B0_BrL_hqlo : le5 hn_B0_BrL_hqlo hp_B0_BrL_hqlo = true := by rfl
def hn_B0_BrL_hat : P5 := (add5 (add5 (fsc5 3264 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_sMB one5)))))) (fsc5 3264 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_sMB (m_B0_t (m_B0_vB one5)))))))) (fsc5 19652 (m_B0_UB (m_B0_WLdt (m_B0_b2 (m_B0_s (m_B0_tmS (m_B0_vB one5))))))))
def hp_B0_BrL_hat : P5 := (add5 (add5 (fsc5 55488 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_sMB (m_B0_vB one5)))))) (fsc5 48 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_sMB (m_B0_t one5)))))))) (fsc5 48 (m_B0_Mt1 (m_B0_dm (m_B0_dm (m_B0_s (m_B0_sMB (m_B0_t one5))))))))
theorem chk_B0_BrL_hat : le5 hn_B0_BrL_hat hp_B0_BrL_hat = true := by rfl
def hn_B0_BrL_b2b : P5 := (fsc5 289 (m_B0_UB (m_B0_WLdt one5)))
def hp_B0_BrL_b2b : P5 := (m_B0_linL (m_B0_sMB one5))
theorem chk_B0_BrL_b2b : le5 hn_B0_BrL_b2b hp_B0_BrL_b2b = true := by rfl
def hn_B0_BrL_b1alo : P5 := (add5 (add5 (fsc5 3264 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_s one5)))))) (fsc5 3264 (m_B0_Mt1 (m_B0_Y (m_B0_b2 (m_B0_dm (m_B0_t (m_B0_vB one5)))))))) (fsc5 68 (m_B0_Y (m_B0_b2 (m_B0_linL (m_B0_s (m_B0_t (m_B0_vB one5))))))))
def hp_B0_BrL_b1alo : P5 := (add5 (add5 (fsc5 55488 (m_B0_Mt1 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_vB one5)))))) (fsc5 1156 (m_B0_b2 (m_B0_linL (m_B0_s (m_B0_s (m_B0_vB one5))))))) (add5 (fsc5 48 (m_B0_Mt1 (m_B0_Y (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_t one5))))))) (fsc5 48 (m_B0_Mt1 (m_B0_Y (m_B0_dm (m_B0_dm (m_B0_s (m_B0_t one5)))))))))
theorem chk_B0_BrL_b1alo : le5 hn_B0_BrL_b1alo hp_B0_BrL_b1alo = true := by rfl
def hn_B0_BrR_D1 : P5 := (add5 one5 (fsc5 136 (m_B0_b2 (m_B0_s one5))))
def hp_B0_BrR_D1 : P5 := (fsc5 4 (m_B0_b2 (m_B0_sMB (m_B0_t one5))))
theorem chk_B0_BrR_D1 : le5 hn_B0_BrR_D1 hp_B0_BrR_D1 = true := by rfl
def hn_B0_BrR_S1 : P5 := (add5 one5 (fsc5 136 (m_B0_b2 (m_B0_s one5))))
def hp_B0_BrR_S1 : P5 := (fsc5 4 (m_B0_dm (m_B0_sMB (m_B0_t one5))))
theorem chk_B0_BrR_S1 : le5 hn_B0_BrR_S1 hp_B0_BrR_S1 = true := by rfl
def hn_B0_BrR_wj : P5 := (fsc5 34 (m_B0_s (m_B0_w one5)))
def hp_B0_BrR_wj : P5 := (m_B0_dm (m_B0_sMB (m_B0_t one5)))
theorem chk_B0_BrR_wj : le5 hn_B0_BrR_wj hp_B0_BrR_wj = true := by rfl
def hn_B0_BrR_bqlo : P5 := (add5 (add5 one5 (fsc5 136 (m_B0_b2 (m_B0_dm (m_B0_s one5))))) (fsc5 68 (m_B0_b2 (m_B0_sMB (m_B0_t (m_B0_vB one5))))))
def hp_B0_BrR_bqlo : P5 := (add5 (add5 (fsc5 2312 (m_B0_b2 (m_B0_s (m_B0_vB one5)))) (m_B0_b2 (m_B0_dm (m_B0_sMB (m_B0_t one5))))) (m_B0_dm (m_B0_dm (m_B0_sMB (m_B0_t one5)))))
theorem chk_B0_BrR_bqlo : le5 hn_B0_BrR_bqlo hp_B0_BrR_bqlo = true := by rfl
def hn_B0_BrR_balo : P5 := (add5 (add5 one5 (fsc5 136 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_s one5)))))) (fsc5 68 (m_B0_b2 (m_B0_dm (m_B0_sMB (m_B0_t (m_B0_vB one5)))))))
def hp_B0_BrR_balo : P5 := (add5 (add5 (fsc5 2312 (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_vB one5))))) (m_B0_b2 (m_B0_dm (m_B0_s (m_B0_sMB (m_B0_t one5)))))) (m_B0_dm (m_B0_dm (m_B0_s (m_B0_sMB (m_B0_t one5))))))
theorem chk_B0_BrR_balo : le5 hn_B0_BrR_balo hp_B0_BrR_balo = true := by rfl
def hn_B0_BrR_taillo : P5 := (add5 (fsc5 136 (m_B0_b2 (m_B0_s (m_B0_s one5)))) (fsc5 68 (m_B0_b2 (m_B0_sMB (m_B0_t (m_B0_vB one5))))))
def hp_B0_BrR_taillo : P5 := (add5 (fsc5 2312 (m_B0_b2 (m_B0_s (m_B0_vB one5)))) (fsc5 4 (m_B0_dm (m_B0_s (m_B0_sMB (m_B0_t one5))))))
theorem chk_B0_BrR_taillo : le5 hn_B0_BrR_taillo hp_B0_BrR_taillo = true := by rfl

theorem cert_B0_wlt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt : Nat) (dm : Nat) (w : Nat) (h_Mt : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 69 = Mt) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_w : 86 * x0 + 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 281 = w) :
    17 * (w : Int) < ((Mt : Int) + 34) * dm := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_wlt hp_B0_wlt chk_B0_wlt
  simp only [hn_B0_wlt, hp_B0_wlt, m_B0_Mt, m_B0_dm, m_B0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt 19 12 55 19 3 69 h_Mt, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp w 86 23 172 86 10 281 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_b2pos (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) :
    1 ≤ (b2 : Int) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_b2pos hp_B0_b2pos chk_B0_b2pos
  simp only [hn_B0_b2pos, hp_B0_b2pos, m_B0_b2, one5, ev5_c5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B0_dm_eps (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) :
    1 ≤ (dm : Int) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_dm_eps hp_B0_dm_eps chk_B0_dm_eps
  simp only [hn_B0_dm_eps, hp_B0_dm_eps, m_B0_dm, one5, ev5_c5, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B0_D1t (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (tmS : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) :
    1 ≤ 4 * (b2 : Int) * tmS := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_D1t hp_B0_D1t chk_B0_D1t
  simp only [hn_B0_D1t, hp_B0_D1t, m_B0_b2, m_B0_tmS, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B0_S1t (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (t : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (dm : Int) * t - 68 * b2 := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_S1t hp_B0_S1t chk_B0_S1t
  simp only [hn_B0_S1t, hp_B0_S1t, m_B0_b2, m_B0_dm, m_B0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_bqt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_bqt hp_B0_bqt chk_B0_bqt
  simp only [hn_B0_bqt, hp_B0_bqt, m_B0_b2, m_B0_dm, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_bat (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_bat hp_B0_bat chk_B0_bat
  simp only [hn_B0_bat, hp_B0_bat, m_B0_b2, m_B0_dm, m_B0_s, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_tailt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    17 * (4 * (b2 : Int) * tmS) * vB ≤ (s : Int) * (4 * dm * t - 68 * b2) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_tailt hp_B0_tailt chk_B0_tailt
  simp only [hn_B0_tailt, hp_B0_tailt, m_B0_b2, m_B0_dm, m_B0_s, m_B0_t, m_B0_tmS, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_D1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (s : Nat) (t : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (b2 : Int) * (t * Y) - 68 * b2 * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_D1 hp_B0_BrL_D1 chk_B0_BrL_D1
  simp only [hn_B0_BrL_D1, hp_B0_BrL_D1, m_B0_Y, m_B0_b2, m_B0_s, m_B0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_S1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (dm : Int) * (t * Y) - 68 * b2 * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_S1 hp_B0_BrL_S1 chk_B0_BrL_S1
  simp only [hn_B0_BrL_S1, hp_B0_BrL_S1, m_B0_Y, m_B0_b2, m_B0_dm, m_B0_s, m_B0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_wj (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_w : 86 * x0 + 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 281 = w) :
    17 * (w : Int) * s ≤ t * Y * dm := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_wj hp_B0_BrL_wj chk_B0_BrL_wj
  simp only [hn_B0_BrL_wj, hp_B0_BrL_wj, m_B0_Y, m_B0_dm, m_B0_s, m_B0_t, m_B0_w, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp w 86 23 172 86 10 281 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_bqlo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * (t * Y) - (68 * b2 * dm - 1156 * b2 * vB) * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_bqlo hp_B0_BrL_bqlo chk_B0_BrL_bqlo
  simp only [hn_B0_BrL_bqlo, hp_B0_BrL_bqlo, m_B0_Y, m_B0_b2, m_B0_dm, m_B0_s, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_balo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * Y) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_balo hp_B0_BrL_balo chk_B0_BrL_balo
  simp only [hn_B0_BrL_balo, hp_B0_BrL_balo, m_B0_Y, m_B0_b2, m_B0_dm, m_B0_s, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_taillo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    17 * (4 * (b2 : Int) * (t * Y) - 68 * b2 * s) * vB ≤ (s : Int) * (4 * dm * (t * Y) - 68 * b2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_taillo hp_B0_BrL_taillo chk_B0_BrL_taillo
  simp only [hn_B0_BrL_taillo, hp_B0_BrL_taillo, m_B0_Y, m_B0_b2, m_B0_dm, m_B0_s, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_gt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WL : Nat) (b2 : Nat) (dm : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_WL : 5 * x0 + 3 * u1 + 2 * dt + 10 * e3 + 1 * zp + 10 = WL) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * (2 * Mt1) * S1) ≤ (sMB : Int) * S1 * WL := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_gt hp_B0_BrL_gt chk_B0_BrL_gt
  simp only [hn_B0_BrL_gt, hp_B0_BrL_gt, m_B0_Mt1, m_B0_WL, m_B0_b2, m_B0_dm, m_B0_sMB, m_B0_t, m_B0_tmS, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp WL 5 3 2 10 1 10 h_WL, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_glo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WL : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_WL : 5 * x0 + 3 * u1 + 2 * dt + 10 * e3 + 1 * zp + 10 = WL) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * Y) - 68 * b2 * s; let S1 := 4 * (dm : Int) * (t * Y) - 68 * b2 * s; 4 * (vB : Int) * (6 * (t * Y) * D1 - 2 * (s : Int) * (2 * Mt1) * S1) ≤ (s : Int) * sMB * S1 * WL := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_glo hp_B0_BrL_glo chk_B0_BrL_glo
  simp only [hn_B0_BrL_glo, hp_B0_BrL_glo, m_B0_Mt1, m_B0_WL, m_B0_Y, m_B0_b2, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp WL 5 3 2 10 1 10 h_WL, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_hqt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WLdt : Nat) (b2 : Nat) (dm : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WLdt * D1 ≤ 48 * sMB * Mt1 * bq := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_hqt hp_B0_BrL_hqt chk_B0_BrL_hqt
  simp only [hn_B0_BrL_hqt, hp_B0_BrL_hqt, m_B0_Mt1, m_B0_UB, m_B0_WLdt, m_B0_b2, m_B0_dm, m_B0_sMB, m_B0_t, m_B0_tmS, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_hqlo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WLdt : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * Y) - 68 * b2 * s; let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * (t * Y) - (68 * b2 * dm - 1156 * b2 * vB) * s; 4913 * (UB : Int) * vB * WLdt * D1 ≤ 48 * sMB * Mt1 * bq := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_hqlo hp_B0_BrL_hqlo chk_B0_BrL_hqlo
  simp only [hn_B0_BrL_hqlo, hp_B0_BrL_hqlo, m_B0_Mt1, m_B0_UB, m_B0_WLdt, m_B0_Y, m_B0_b2, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_hat (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WLdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (s : Int) * UB * vB * WLdt * D1 ≤ 48 * sMB * Mt1 * ba := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_hat hp_B0_BrL_hat chk_B0_BrL_hat
  simp only [hn_B0_BrL_hat, hp_B0_BrL_hat, m_B0_Mt1, m_B0_UB, m_B0_WLdt, m_B0_b2, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, m_B0_tmS, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_b2b (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (UB : Nat) (WLdt : Nat) (linL : Nat) (sMB : Nat) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_linL : 30 * x0 + 56 * u1 + 200 * dt + 100 * e3 + 10 * zp + 160 = linL) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) :
    289 * (UB : Int) * WLdt ≤ (sMB : Int) * linL := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_b2b hp_B0_BrL_b2b chk_B0_BrL_b2b
  simp only [hn_B0_BrL_b2b, hp_B0_BrL_b2b, m_B0_UB, m_B0_WLdt, m_B0_linL, m_B0_sMB, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp linL 30 56 200 100 10 160 h_linL, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrL_b1alo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (linL : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_linL : 30 * x0 + 56 * u1 + 200 * dt + 100 * e3 + 10 * zp + 160 = linL) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * Y) - 68 * b2 * s; let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * Y) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * s; 17 * D1 * (s : Int) * vB * linL ≤ 48 * Mt1 * ba := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrL_b1alo hp_B0_BrL_b1alo chk_B0_BrL_b1alo
  simp only [hn_B0_BrL_b1alo, hp_B0_BrL_b1alo, m_B0_Mt1, m_B0_Y, m_B0_b2, m_B0_dm, m_B0_linL, m_B0_s, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp linL 30 56 200 100 10 160 h_linL, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrR_D1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (s : Nat) (sMB : Nat) (t : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrR_D1 hp_B0_BrR_D1 chk_B0_BrR_D1
  simp only [hn_B0_BrR_D1, hp_B0_BrR_D1, m_B0_b2, m_B0_s, m_B0_sMB, m_B0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrR_S1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (dm : Int) * (t * sMB) - 68 * b2 * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrR_S1 hp_B0_BrR_S1 chk_B0_BrR_S1
  simp only [hn_B0_BrR_S1, hp_B0_BrR_S1, m_B0_b2, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrR_wj (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (w : Nat) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_w : 86 * x0 + 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 281 = w) :
    17 * (w : Int) * (2 * s) ≤ t * sMB * dm := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrR_wj hp_B0_BrR_wj chk_B0_BrR_wj
  simp only [hn_B0_BrR_wj, hp_B0_BrR_wj, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, m_B0_w, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp w 86 23 172 86 10 281 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrR_bqlo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrR_bqlo hp_B0_BrR_bqlo chk_B0_BrR_bqlo
  simp only [hn_B0_BrR_bqlo, hp_B0_BrR_bqlo, m_B0_b2, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrR_balo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrR_balo hp_B0_BrR_balo chk_B0_BrR_balo
  simp only [hn_B0_BrR_balo, hp_B0_BrR_balo, m_B0_b2, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_BrR_taillo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    17 * (4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s)) * vB ≤ (s : Int) * (4 * dm * (t * sMB) - 68 * b2 * (2 * s)) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B0_BrR_taillo hp_B0_BrR_taillo chk_B0_BrR_taillo
  simp only [hn_B0_BrR_taillo, hp_B0_BrR_taillo, m_B0_b2, m_B0_dm, m_B0_s, m_B0_sMB, m_B0_t, m_B0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 149 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C1_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 86
def m_B0_C1_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B0_C1_WR : P5 → P5 := mulLin5 6 11 2 16 1 12
def m_B0_C1_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 36
def m_B0_C1_b2 : P5 → P5 := mulLin5 43 63 86 43 5 149
def m_B0_C1_dm : P5 → P5 := mulLin5 43 46 86 43 5 132
def m_B0_C1_s : P5 → P5 := mulLin5 36 48 55 19 3 120
def m_B0_C1_sMB : P5 → P5 := mulLin5 55 79 110 38 6 206
def m_B0_C1_t : P5 → P5 := mulLin5 24 32 31 24 2 80
def m_B0_C1_tmS : P5 → P5 := mulLin5 24 32 31 24 2 63
def m_B0_C1_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B0_C1_gt : P5 := (add5 (add5 (fsc5 68 (m_B0_C1_WR (m_B0_C1_b2 (m_B0_C1_s one5)))) (fsc5 544 (m_B0_C1_b2 (m_B0_C1_sMB (m_B0_C1_vB one5))))) (fsc5 96 (m_B0_C1_b2 (m_B0_C1_t (m_B0_C1_tmS (m_B0_C1_vB one5))))))
def hp_B0_C1_gt : P5 := (add5 (fsc5 4 (m_B0_C1_WR (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_t one5))))) (fsc5 32 (m_B0_C1_dm (m_B0_C1_sMB (m_B0_C1_t (m_B0_C1_vB one5))))))
theorem chk_B0_C1_gt : le5 hn_B0_C1_gt hp_B0_C1_gt = true := by rfl
def hn_B0_C1_glo : P5 := (add5 (add5 (fsc5 272 (m_B0_C1_WR (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_s (m_B0_C1_s one5)))))) (fsc5 2176 (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_s (m_B0_C1_sMB (m_B0_C1_vB one5))))))) (fsc5 96 (m_B0_C1_b2 (m_B0_C1_sMB (m_B0_C1_sMB (m_B0_C1_t (m_B0_C1_t (m_B0_C1_vB one5))))))))
def hp_B0_C1_glo : P5 := (add5 (add5 (fsc5 3264 (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_sMB (m_B0_C1_t (m_B0_C1_vB one5)))))) (fsc5 8 (m_B0_C1_WR (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_s (m_B0_C1_sMB (m_B0_C1_t one5)))))))) (fsc5 64 (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_sMB (m_B0_C1_sMB (m_B0_C1_t (m_B0_C1_vB one5))))))))
theorem chk_B0_C1_glo : le5 hn_B0_C1_glo hp_B0_C1_glo = true := by rfl
def hn_B0_C1_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_s one5))))) (fsc5 3264 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_t (m_B0_C1_vB one5))))))) (fsc5 19652 (m_B0_C1_UB (m_B0_C1_WRdt (m_B0_C1_b2 (m_B0_C1_tmS (m_B0_C1_vB one5)))))))
def hp_B0_C1_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_vB one5))))) (fsc5 48 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_t one5))))))) (fsc5 48 (m_B0_C1_Mt1 (m_B0_C1_dm (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_t one5)))))))
theorem chk_B0_C1_hqt : le5 hn_B0_C1_hqt hp_B0_C1_hqt = true := by rfl
def hn_B0_C1_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_s one5)))))) (fsc5 3264 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_sMB (m_B0_C1_t (m_B0_C1_vB one5)))))))) (fsc5 19652 (m_B0_C1_UB (m_B0_C1_WRdt (m_B0_C1_b2 (m_B0_C1_sMB (m_B0_C1_t (m_B0_C1_vB one5))))))))
def hp_B0_C1_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_s (m_B0_C1_vB one5)))))) (fsc5 668168 (m_B0_C1_UB (m_B0_C1_WRdt (m_B0_C1_b2 (m_B0_C1_s (m_B0_C1_vB one5))))))) (add5 (fsc5 48 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_sMB (m_B0_C1_t one5))))))) (fsc5 48 (m_B0_C1_Mt1 (m_B0_C1_dm (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_sMB (m_B0_C1_t one5)))))))))
theorem chk_B0_C1_hqlo : le5 hn_B0_C1_hqlo hp_B0_C1_hqlo = true := by rfl
def hn_B0_C1_hat : P5 := (add5 (add5 (fsc5 3264 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_s one5))))) (fsc5 3264 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_t (m_B0_C1_vB one5))))))) (fsc5 19652 (m_B0_C1_UB (m_B0_C1_WRdt (m_B0_C1_b2 (m_B0_C1_tmS (m_B0_C1_vB one5)))))))
def hp_B0_C1_hat : P5 := (add5 (add5 (fsc5 55488 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_vB one5))))) (fsc5 48 (m_B0_C1_Mt1 (m_B0_C1_b2 (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_t one5))))))) (fsc5 48 (m_B0_C1_Mt1 (m_B0_C1_dm (m_B0_C1_dm (m_B0_C1_s (m_B0_C1_t one5)))))))
theorem chk_B0_C1_hat : le5 hn_B0_C1_hat hp_B0_C1_hat = true := by rfl

theorem cert_B0_C1_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 6 * a + 11 * b + 2 * dt + 16 * e3 + 1 * zp + 12 = WR) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C1_gt hp_B0_C1_gt chk_B0_C1_gt
  simp only [hn_B0_C1_gt, hp_B0_C1_gt, m_B0_C1_WR, m_B0_C1_b2, m_B0_C1_dm, m_B0_C1_s, m_B0_C1_sMB, m_B0_C1_t, m_B0_C1_tmS, m_B0_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 6 11 2 16 1 12 h_WR, ev_m a b dt e3 zp b2 43 63 86 43 5 149 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp sMB 55 79 110 38 6 206 h_sMB, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp tmS 24 32 31 24 2 63 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C1_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 6 * a + 11 * b + 2 * dt + 16 * e3 + 1 * zp + 12 = WR) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C1_glo hp_B0_C1_glo chk_B0_C1_glo
  simp only [hn_B0_C1_glo, hp_B0_C1_glo, m_B0_C1_WR, m_B0_C1_b2, m_B0_C1_dm, m_B0_C1_s, m_B0_C1_sMB, m_B0_C1_t, m_B0_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 6 11 2 16 1 12 h_WR, ev_m a b dt e3 zp b2 43 63 86 43 5 149 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp sMB 55 79 110 38 6 206 h_sMB, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C1_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C1_hqt hp_B0_C1_hqt chk_B0_C1_hqt
  simp only [hn_B0_C1_hqt, hp_B0_C1_hqt, m_B0_C1_Mt1, m_B0_C1_UB, m_B0_C1_WRdt, m_B0_C1_b2, m_B0_C1_dm, m_B0_C1_s, m_B0_C1_t, m_B0_C1_tmS, m_B0_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 19 31 55 19 3 86 h_Mt1, ev_m a b dt e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp WRdt 6 11 18 16 1 36 h_WRdt, ev_m a b dt e3 zp b2 43 63 86 43 5 149 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp tmS 24 32 31 24 2 63 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C1_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C1_hqlo hp_B0_C1_hqlo chk_B0_C1_hqlo
  simp only [hn_B0_C1_hqlo, hp_B0_C1_hqlo, m_B0_C1_Mt1, m_B0_C1_UB, m_B0_C1_WRdt, m_B0_C1_b2, m_B0_C1_dm, m_B0_C1_s, m_B0_C1_sMB, m_B0_C1_t, m_B0_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 19 31 55 19 3 86 h_Mt1, ev_m a b dt e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp WRdt 6 11 18 16 1 36 h_WRdt, ev_m a b dt e3 zp b2 43 63 86 43 5 149 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp sMB 55 79 110 38 6 206 h_sMB, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C1_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B0_C1_hat hp_B0_C1_hat chk_B0_C1_hat
  simp only [hn_B0_C1_hat, hp_B0_C1_hat, m_B0_C1_Mt1, m_B0_C1_UB, m_B0_C1_WRdt, m_B0_C1_b2, m_B0_C1_dm, m_B0_C1_s, m_B0_C1_t, m_B0_C1_tmS, m_B0_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 19 31 55 19 3 86 h_Mt1, ev_m a b dt e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp WRdt 6 11 18 16 1 36 h_WRdt, ev_m a b dt e3 zp b2 43 63 86 43 5 149 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp tmS 24 32 31 24 2 63 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C1sh0_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 105
def m_B0_C1sh0_UB : P5 → P5 := mulLin5 1 2 0 0 0 4
def m_B0_C1sh0_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 42
def m_B0_C1sh0_b2 : P5 → P5 := mulLin5 43 63 86 43 5 192
def m_B0_C1sh0_dm : P5 → P5 := mulLin5 43 46 86 43 5 175
def m_B0_C1sh0_s : P5 → P5 := mulLin5 36 48 55 19 3 156
def m_B0_C1sh0_sMB : P5 → P5 := mulLin5 55 79 110 38 6 261
def m_B0_C1sh0_t : P5 → P5 := mulLin5 24 32 31 24 2 104
def m_B0_C1sh0_vB : P5 → P5 := mulLin5 1 1 0 0 0 3

def hn_B0_C1sh0_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C1sh0_Mt1 (m_B0_C1sh0_b2 (m_B0_C1sh0_dm (m_B0_C1sh0_s (m_B0_C1sh0_s one5)))))) (fsc5 3264 (m_B0_C1sh0_Mt1 (m_B0_C1sh0_b2 (m_B0_C1sh0_dm (m_B0_C1sh0_sMB (m_B0_C1sh0_t (m_B0_C1sh0_vB one5)))))))) (fsc5 19652 (m_B0_C1sh0_UB (m_B0_C1sh0_WRdt (m_B0_C1sh0_b2 (m_B0_C1sh0_sMB (m_B0_C1sh0_t (m_B0_C1sh0_vB one5))))))))
def hp_B0_C1sh0_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C1sh0_Mt1 (m_B0_C1sh0_b2 (m_B0_C1sh0_dm (m_B0_C1sh0_s (m_B0_C1sh0_vB one5)))))) (fsc5 668168 (m_B0_C1sh0_UB (m_B0_C1sh0_WRdt (m_B0_C1sh0_b2 (m_B0_C1sh0_s (m_B0_C1sh0_vB one5))))))) (add5 (fsc5 48 (m_B0_C1sh0_Mt1 (m_B0_C1sh0_b2 (m_B0_C1sh0_dm (m_B0_C1sh0_s (m_B0_C1sh0_sMB (m_B0_C1sh0_t one5))))))) (fsc5 48 (m_B0_C1sh0_Mt1 (m_B0_C1sh0_dm (m_B0_C1sh0_dm (m_B0_C1sh0_s (m_B0_C1sh0_sMB (m_B0_C1sh0_t one5)))))))))
theorem chk_B0_C1sh0_halo : le5 hn_B0_C1sh0_halo hp_B0_C1sh0_halo = true := by rfl

theorem cert_B0_C1sh0_halo (a_s : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a_s + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 105 = Mt1) (h_UB : 1 * a_s + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 6 * a_s + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 42 = WRdt) (h_b2 : 43 * a_s + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = b2) (h_dm : 43 * a_s + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 175 = dm) (h_s : 36 * a_s + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 55 * a_s + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 261 = sMB) (h_t : 24 * a_s + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a_s + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a_s b dt e3 zp hn_B0_C1sh0_halo hp_B0_C1sh0_halo chk_B0_C1sh0_halo
  simp only [hn_B0_C1sh0_halo, hp_B0_C1sh0_halo, m_B0_C1sh0_Mt1, m_B0_C1sh0_UB, m_B0_C1sh0_WRdt, m_B0_C1sh0_b2, m_B0_C1sh0_dm, m_B0_C1sh0_s, m_B0_C1sh0_sMB, m_B0_C1sh0_t, m_B0_C1sh0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a_s b dt e3 zp Mt1 19 31 55 19 3 105 h_Mt1, ev_m a_s b dt e3 zp UB 1 2 0 0 0 4 h_UB, ev_m a_s b dt e3 zp WRdt 6 11 18 16 1 42 h_WRdt, ev_m a_s b dt e3 zp b2 43 63 86 43 5 192 h_b2, ev_m a_s b dt e3 zp dm 43 46 86 43 5 175 h_dm, ev_m a_s b dt e3 zp s 36 48 55 19 3 156 h_s, ev_m a_s b dt e3 zp sMB 55 79 110 38 6 261 h_sMB, ev_m a_s b dt e3 zp t 24 32 31 24 2 104 h_t, ev_m a_s b dt e3 zp vB 1 1 0 0 0 3 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C1sh1_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 117
def m_B0_C1sh1_UB : P5 → P5 := mulLin5 1 2 0 0 0 5
def m_B0_C1sh1_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 47
def m_B0_C1sh1_b2 : P5 → P5 := mulLin5 43 63 86 43 5 212
def m_B0_C1sh1_dm : P5 → P5 := mulLin5 43 46 86 43 5 178
def m_B0_C1sh1_s : P5 → P5 := mulLin5 36 48 55 19 3 168
def m_B0_C1sh1_sMB : P5 → P5 := mulLin5 55 79 110 38 6 285
def m_B0_C1sh1_t : P5 → P5 := mulLin5 24 32 31 24 2 112
def m_B0_C1sh1_vB : P5 → P5 := mulLin5 1 1 0 0 0 3

def hn_B0_C1sh1_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C1sh1_Mt1 (m_B0_C1sh1_b2 (m_B0_C1sh1_dm (m_B0_C1sh1_s (m_B0_C1sh1_s one5)))))) (fsc5 3264 (m_B0_C1sh1_Mt1 (m_B0_C1sh1_b2 (m_B0_C1sh1_dm (m_B0_C1sh1_sMB (m_B0_C1sh1_t (m_B0_C1sh1_vB one5)))))))) (fsc5 19652 (m_B0_C1sh1_UB (m_B0_C1sh1_WRdt (m_B0_C1sh1_b2 (m_B0_C1sh1_sMB (m_B0_C1sh1_t (m_B0_C1sh1_vB one5))))))))
def hp_B0_C1sh1_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C1sh1_Mt1 (m_B0_C1sh1_b2 (m_B0_C1sh1_dm (m_B0_C1sh1_s (m_B0_C1sh1_vB one5)))))) (fsc5 668168 (m_B0_C1sh1_UB (m_B0_C1sh1_WRdt (m_B0_C1sh1_b2 (m_B0_C1sh1_s (m_B0_C1sh1_vB one5))))))) (add5 (fsc5 48 (m_B0_C1sh1_Mt1 (m_B0_C1sh1_b2 (m_B0_C1sh1_dm (m_B0_C1sh1_s (m_B0_C1sh1_sMB (m_B0_C1sh1_t one5))))))) (fsc5 48 (m_B0_C1sh1_Mt1 (m_B0_C1sh1_dm (m_B0_C1sh1_dm (m_B0_C1sh1_s (m_B0_C1sh1_sMB (m_B0_C1sh1_t one5)))))))))
theorem chk_B0_C1sh1_halo : le5 hn_B0_C1sh1_halo hp_B0_C1sh1_halo = true := by rfl

theorem cert_B0_C1sh1_halo (a : Nat) (b_s : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b_s + 55 * dt + 19 * e3 + 3 * zp + 117 = Mt1) (h_UB : 1 * a + 2 * b_s + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 6 * a + 11 * b_s + 18 * dt + 16 * e3 + 1 * zp + 47 = WRdt) (h_b2 : 43 * a + 63 * b_s + 86 * dt + 43 * e3 + 5 * zp + 212 = b2) (h_dm : 43 * a + 46 * b_s + 86 * dt + 43 * e3 + 5 * zp + 178 = dm) (h_s : 36 * a + 48 * b_s + 55 * dt + 19 * e3 + 3 * zp + 168 = s) (h_sMB : 55 * a + 79 * b_s + 110 * dt + 38 * e3 + 6 * zp + 285 = sMB) (h_t : 24 * a + 32 * b_s + 31 * dt + 24 * e3 + 2 * zp + 112 = t) (h_vB : 1 * a + 1 * b_s + 0 * dt + 0 * e3 + 0 * zp + 3 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b_s dt e3 zp hn_B0_C1sh1_halo hp_B0_C1sh1_halo chk_B0_C1sh1_halo
  simp only [hn_B0_C1sh1_halo, hp_B0_C1sh1_halo, m_B0_C1sh1_Mt1, m_B0_C1sh1_UB, m_B0_C1sh1_WRdt, m_B0_C1sh1_b2, m_B0_C1sh1_dm, m_B0_C1sh1_s, m_B0_C1sh1_sMB, m_B0_C1sh1_t, m_B0_C1sh1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b_s dt e3 zp Mt1 19 31 55 19 3 117 h_Mt1, ev_m a b_s dt e3 zp UB 1 2 0 0 0 5 h_UB, ev_m a b_s dt e3 zp WRdt 6 11 18 16 1 47 h_WRdt, ev_m a b_s dt e3 zp b2 43 63 86 43 5 212 h_b2, ev_m a b_s dt e3 zp dm 43 46 86 43 5 178 h_dm, ev_m a b_s dt e3 zp s 36 48 55 19 3 168 h_s, ev_m a b_s dt e3 zp sMB 55 79 110 38 6 285 h_sMB, ev_m a b_s dt e3 zp t 24 32 31 24 2 112 h_t, ev_m a b_s dt e3 zp vB 1 1 0 0 0 3 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C1sh2_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 141
def m_B0_C1sh2_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B0_C1sh2_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 54
def m_B0_C1sh2_b2 : P5 → P5 := mulLin5 43 63 86 43 5 235
def m_B0_C1sh2_dm : P5 → P5 := mulLin5 43 46 86 43 5 218
def m_B0_C1sh2_s : P5 → P5 := mulLin5 36 48 55 19 3 175
def m_B0_C1sh2_sMB : P5 → P5 := mulLin5 55 79 110 38 6 316
def m_B0_C1sh2_t : P5 → P5 := mulLin5 24 32 31 24 2 111
def m_B0_C1sh2_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B0_C1sh2_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C1sh2_Mt1 (m_B0_C1sh2_b2 (m_B0_C1sh2_dm (m_B0_C1sh2_s (m_B0_C1sh2_s one5)))))) (fsc5 3264 (m_B0_C1sh2_Mt1 (m_B0_C1sh2_b2 (m_B0_C1sh2_dm (m_B0_C1sh2_sMB (m_B0_C1sh2_t (m_B0_C1sh2_vB one5)))))))) (fsc5 19652 (m_B0_C1sh2_UB (m_B0_C1sh2_WRdt (m_B0_C1sh2_b2 (m_B0_C1sh2_sMB (m_B0_C1sh2_t (m_B0_C1sh2_vB one5))))))))
def hp_B0_C1sh2_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C1sh2_Mt1 (m_B0_C1sh2_b2 (m_B0_C1sh2_dm (m_B0_C1sh2_s (m_B0_C1sh2_vB one5)))))) (fsc5 668168 (m_B0_C1sh2_UB (m_B0_C1sh2_WRdt (m_B0_C1sh2_b2 (m_B0_C1sh2_s (m_B0_C1sh2_vB one5))))))) (add5 (fsc5 48 (m_B0_C1sh2_Mt1 (m_B0_C1sh2_b2 (m_B0_C1sh2_dm (m_B0_C1sh2_s (m_B0_C1sh2_sMB (m_B0_C1sh2_t one5))))))) (fsc5 48 (m_B0_C1sh2_Mt1 (m_B0_C1sh2_dm (m_B0_C1sh2_dm (m_B0_C1sh2_s (m_B0_C1sh2_sMB (m_B0_C1sh2_t one5)))))))))
theorem chk_B0_C1sh2_halo : le5 hn_B0_C1sh2_halo hp_B0_C1sh2_halo = true := by rfl

theorem cert_B0_C1sh2_halo (a : Nat) (b : Nat) (dt_s : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt_s + 19 * e3 + 3 * zp + 141 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt_s + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt_s + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt_s + 43 * e3 + 5 * zp + 235 = b2) (h_dm : 43 * a + 46 * b + 86 * dt_s + 43 * e3 + 5 * zp + 218 = dm) (h_s : 36 * a + 48 * b + 55 * dt_s + 19 * e3 + 3 * zp + 175 = s) (h_sMB : 55 * a + 79 * b + 110 * dt_s + 38 * e3 + 6 * zp + 316 = sMB) (h_t : 24 * a + 32 * b + 31 * dt_s + 24 * e3 + 2 * zp + 111 = t) (h_vB : 1 * a + 1 * b + 0 * dt_s + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt_s e3 zp hn_B0_C1sh2_halo hp_B0_C1sh2_halo chk_B0_C1sh2_halo
  simp only [hn_B0_C1sh2_halo, hp_B0_C1sh2_halo, m_B0_C1sh2_Mt1, m_B0_C1sh2_UB, m_B0_C1sh2_WRdt, m_B0_C1sh2_b2, m_B0_C1sh2_dm, m_B0_C1sh2_s, m_B0_C1sh2_sMB, m_B0_C1sh2_t, m_B0_C1sh2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt_s e3 zp Mt1 19 31 55 19 3 141 h_Mt1, ev_m a b dt_s e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt_s e3 zp WRdt 6 11 18 16 1 54 h_WRdt, ev_m a b dt_s e3 zp b2 43 63 86 43 5 235 h_b2, ev_m a b dt_s e3 zp dm 43 46 86 43 5 218 h_dm, ev_m a b dt_s e3 zp s 36 48 55 19 3 175 h_s, ev_m a b dt_s e3 zp sMB 55 79 110 38 6 316 h_sMB, ev_m a b dt_s e3 zp t 24 32 31 24 2 111 h_t, ev_m a b dt_s e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C1sh3_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 105
def m_B0_C1sh3_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B0_C1sh3_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 52
def m_B0_C1sh3_b2 : P5 → P5 := mulLin5 43 63 86 43 5 192
def m_B0_C1sh3_dm : P5 → P5 := mulLin5 43 46 86 43 5 175
def m_B0_C1sh3_s : P5 → P5 := mulLin5 36 48 55 19 3 139
def m_B0_C1sh3_sMB : P5 → P5 := mulLin5 55 79 110 38 6 244
def m_B0_C1sh3_t : P5 → P5 := mulLin5 24 32 31 24 2 104
def m_B0_C1sh3_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B0_C1sh3_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C1sh3_Mt1 (m_B0_C1sh3_b2 (m_B0_C1sh3_dm (m_B0_C1sh3_s (m_B0_C1sh3_s one5)))))) (fsc5 3264 (m_B0_C1sh3_Mt1 (m_B0_C1sh3_b2 (m_B0_C1sh3_dm (m_B0_C1sh3_sMB (m_B0_C1sh3_t (m_B0_C1sh3_vB one5)))))))) (fsc5 19652 (m_B0_C1sh3_UB (m_B0_C1sh3_WRdt (m_B0_C1sh3_b2 (m_B0_C1sh3_sMB (m_B0_C1sh3_t (m_B0_C1sh3_vB one5))))))))
def hp_B0_C1sh3_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C1sh3_Mt1 (m_B0_C1sh3_b2 (m_B0_C1sh3_dm (m_B0_C1sh3_s (m_B0_C1sh3_vB one5)))))) (fsc5 668168 (m_B0_C1sh3_UB (m_B0_C1sh3_WRdt (m_B0_C1sh3_b2 (m_B0_C1sh3_s (m_B0_C1sh3_vB one5))))))) (add5 (fsc5 48 (m_B0_C1sh3_Mt1 (m_B0_C1sh3_b2 (m_B0_C1sh3_dm (m_B0_C1sh3_s (m_B0_C1sh3_sMB (m_B0_C1sh3_t one5))))))) (fsc5 48 (m_B0_C1sh3_Mt1 (m_B0_C1sh3_dm (m_B0_C1sh3_dm (m_B0_C1sh3_s (m_B0_C1sh3_sMB (m_B0_C1sh3_t one5)))))))))
theorem chk_B0_C1sh3_halo : le5 hn_B0_C1sh3_halo hp_B0_C1sh3_halo = true := by rfl

theorem cert_B0_C1sh3_halo (a : Nat) (b : Nat) (dt : Nat) (e3_s : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3_s + 3 * zp + 105 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3_s + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3_s + 1 * zp + 52 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3_s + 5 * zp + 192 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3_s + 5 * zp + 175 = dm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3_s + 3 * zp + 139 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3_s + 6 * zp + 244 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3_s + 2 * zp + 104 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3_s + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3_s zp hn_B0_C1sh3_halo hp_B0_C1sh3_halo chk_B0_C1sh3_halo
  simp only [hn_B0_C1sh3_halo, hp_B0_C1sh3_halo, m_B0_C1sh3_Mt1, m_B0_C1sh3_UB, m_B0_C1sh3_WRdt, m_B0_C1sh3_b2, m_B0_C1sh3_dm, m_B0_C1sh3_s, m_B0_C1sh3_sMB, m_B0_C1sh3_t, m_B0_C1sh3_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3_s zp Mt1 19 31 55 19 3 105 h_Mt1, ev_m a b dt e3_s zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3_s zp WRdt 6 11 18 16 1 52 h_WRdt, ev_m a b dt e3_s zp b2 43 63 86 43 5 192 h_b2, ev_m a b dt e3_s zp dm 43 46 86 43 5 175 h_dm, ev_m a b dt e3_s zp s 36 48 55 19 3 139 h_s, ev_m a b dt e3_s zp sMB 55 79 110 38 6 244 h_sMB, ev_m a b dt e3_s zp t 24 32 31 24 2 104 h_t, ev_m a b dt e3_s zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C1sh4_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 89
def m_B0_C1sh4_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B0_C1sh4_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 37
def m_B0_C1sh4_b2 : P5 → P5 := mulLin5 43 63 86 43 5 154
def m_B0_C1sh4_dm : P5 → P5 := mulLin5 43 46 86 43 5 137
def m_B0_C1sh4_s : P5 → P5 := mulLin5 36 48 55 19 3 123
def m_B0_C1sh4_sMB : P5 → P5 := mulLin5 55 79 110 38 6 212
def m_B0_C1sh4_t : P5 → P5 := mulLin5 24 32 31 24 2 82
def m_B0_C1sh4_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B0_C1sh4_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C1sh4_Mt1 (m_B0_C1sh4_b2 (m_B0_C1sh4_dm (m_B0_C1sh4_s (m_B0_C1sh4_s one5)))))) (fsc5 3264 (m_B0_C1sh4_Mt1 (m_B0_C1sh4_b2 (m_B0_C1sh4_dm (m_B0_C1sh4_sMB (m_B0_C1sh4_t (m_B0_C1sh4_vB one5)))))))) (fsc5 19652 (m_B0_C1sh4_UB (m_B0_C1sh4_WRdt (m_B0_C1sh4_b2 (m_B0_C1sh4_sMB (m_B0_C1sh4_t (m_B0_C1sh4_vB one5))))))))
def hp_B0_C1sh4_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C1sh4_Mt1 (m_B0_C1sh4_b2 (m_B0_C1sh4_dm (m_B0_C1sh4_s (m_B0_C1sh4_vB one5)))))) (fsc5 668168 (m_B0_C1sh4_UB (m_B0_C1sh4_WRdt (m_B0_C1sh4_b2 (m_B0_C1sh4_s (m_B0_C1sh4_vB one5))))))) (add5 (fsc5 48 (m_B0_C1sh4_Mt1 (m_B0_C1sh4_b2 (m_B0_C1sh4_dm (m_B0_C1sh4_s (m_B0_C1sh4_sMB (m_B0_C1sh4_t one5))))))) (fsc5 48 (m_B0_C1sh4_Mt1 (m_B0_C1sh4_dm (m_B0_C1sh4_dm (m_B0_C1sh4_s (m_B0_C1sh4_sMB (m_B0_C1sh4_t one5)))))))))
theorem chk_B0_C1sh4_halo : le5 hn_B0_C1sh4_halo hp_B0_C1sh4_halo = true := by rfl

theorem cert_B0_C1sh4_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp_s : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp_s + 89 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp_s + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp_s + 37 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp_s + 154 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp_s + 137 = dm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp_s + 123 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp_s + 212 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp_s + 82 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp_s + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp_s hn_B0_C1sh4_halo hp_B0_C1sh4_halo chk_B0_C1sh4_halo
  simp only [hn_B0_C1sh4_halo, hp_B0_C1sh4_halo, m_B0_C1sh4_Mt1, m_B0_C1sh4_UB, m_B0_C1sh4_WRdt, m_B0_C1sh4_b2, m_B0_C1sh4_dm, m_B0_C1sh4_s, m_B0_C1sh4_sMB, m_B0_C1sh4_t, m_B0_C1sh4_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp_s Mt1 19 31 55 19 3 89 h_Mt1, ev_m a b dt e3 zp_s UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp_s WRdt 6 11 18 16 1 37 h_WRdt, ev_m a b dt e3 zp_s b2 43 63 86 43 5 154 h_b2, ev_m a b dt e3 zp_s dm 43 46 86 43 5 137 h_dm, ev_m a b dt e3 zp_s s 36 48 55 19 3 123 h_s, ev_m a b dt e3 zp_s sMB 55 79 110 38 6 212 h_sMB, ev_m a b dt e3 zp_s t 24 32 31 24 2 82 h_t, ev_m a b dt e3 zp_s vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C2_Mt1 : P5 → P5 := mulLin5 31 43 55 19 3 98
def m_B0_C2_UB : P5 → P5 := mulLin5 2 3 0 0 0 4
def m_B0_C2_WR : P5 → P5 := mulLin5 12 18 2 16 1 30
def m_B0_C2_WRdt : P5 → P5 := mulLin5 12 18 18 16 1 54
def m_B0_C2_b2 : P5 → P5 := mulLin5 63 83 86 43 5 169
def m_B0_C2_dm : P5 → P5 := mulLin5 46 49 86 43 5 135
def m_B0_C2_s : P5 → P5 := mulLin5 48 60 55 19 3 132
def m_B0_C2_sMB : P5 → P5 := mulLin5 79 103 110 38 6 230
def m_B0_C2_t : P5 → P5 := mulLin5 32 40 31 24 2 88
def m_B0_C2_tmS : P5 → P5 := mulLin5 32 40 31 24 2 71
def m_B0_C2_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B0_C2_gt : P5 := (add5 (add5 (fsc5 68 (m_B0_C2_WR (m_B0_C2_b2 (m_B0_C2_s one5)))) (fsc5 544 (m_B0_C2_b2 (m_B0_C2_sMB (m_B0_C2_vB one5))))) (fsc5 96 (m_B0_C2_b2 (m_B0_C2_t (m_B0_C2_tmS (m_B0_C2_vB one5))))))
def hp_B0_C2_gt : P5 := (add5 (fsc5 4 (m_B0_C2_WR (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_t one5))))) (fsc5 32 (m_B0_C2_dm (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_vB one5))))))
theorem chk_B0_C2_gt : le5 hn_B0_C2_gt hp_B0_C2_gt = true := by rfl
def hn_B0_C2_glo : P5 := (add5 (add5 (fsc5 272 (m_B0_C2_WR (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_s (m_B0_C2_s one5)))))) (fsc5 2176 (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_vB one5))))))) (fsc5 96 (m_B0_C2_b2 (m_B0_C2_sMB (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_t (m_B0_C2_vB one5))))))))
def hp_B0_C2_glo : P5 := (add5 (add5 (fsc5 3264 (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_vB one5)))))) (fsc5 8 (m_B0_C2_WR (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_t one5)))))))) (fsc5 64 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_vB one5))))))))
theorem chk_B0_C2_glo : le5 hn_B0_C2_glo hp_B0_C2_glo = true := by rfl
def hn_B0_C2_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s one5))))) (fsc5 3264 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_t (m_B0_C2_vB one5))))))) (fsc5 19652 (m_B0_C2_UB (m_B0_C2_WRdt (m_B0_C2_b2 (m_B0_C2_tmS (m_B0_C2_vB one5)))))))
def hp_B0_C2_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_vB one5))))) (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_t one5))))))) (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_dm (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_t one5)))))))
theorem chk_B0_C2_hqt : le5 hn_B0_C2_hqt hp_B0_C2_hqt = true := by rfl
def hn_B0_C2_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_s one5)))))) (fsc5 3264 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_vB one5)))))))) (fsc5 19652 (m_B0_C2_UB (m_B0_C2_WRdt (m_B0_C2_b2 (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_vB one5))))))))
def hp_B0_C2_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_s (m_B0_C2_vB one5)))))) (fsc5 668168 (m_B0_C2_UB (m_B0_C2_WRdt (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_vB one5))))))) (add5 (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_t one5))))))) (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_dm (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_t one5)))))))))
theorem chk_B0_C2_hqlo : le5 hn_B0_C2_hqlo hp_B0_C2_hqlo = true := by rfl
def hn_B0_C2_hat : P5 := (add5 (add5 (fsc5 3264 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s one5))))) (fsc5 3264 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_t (m_B0_C2_vB one5))))))) (fsc5 19652 (m_B0_C2_UB (m_B0_C2_WRdt (m_B0_C2_b2 (m_B0_C2_tmS (m_B0_C2_vB one5)))))))
def hp_B0_C2_hat : P5 := (add5 (add5 (fsc5 55488 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_vB one5))))) (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_t one5))))))) (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_dm (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_t one5)))))))
theorem chk_B0_C2_hat : le5 hn_B0_C2_hat hp_B0_C2_hat = true := by rfl
def hn_B0_C2_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_s one5)))))) (fsc5 3264 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_vB one5)))))))) (fsc5 19652 (m_B0_C2_UB (m_B0_C2_WRdt (m_B0_C2_b2 (m_B0_C2_sMB (m_B0_C2_t (m_B0_C2_vB one5))))))))
def hp_B0_C2_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_vB one5)))))) (fsc5 668168 (m_B0_C2_UB (m_B0_C2_WRdt (m_B0_C2_b2 (m_B0_C2_s (m_B0_C2_vB one5))))))) (add5 (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_b2 (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_t one5))))))) (fsc5 48 (m_B0_C2_Mt1 (m_B0_C2_dm (m_B0_C2_dm (m_B0_C2_s (m_B0_C2_sMB (m_B0_C2_t one5)))))))))
theorem chk_B0_C2_halo : le5 hn_B0_C2_halo hp_B0_C2_halo = true := by rfl

theorem cert_B0_C2_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 12 * a + 18 * b + 2 * dt + 16 * e3 + 1 * zp + 30 = WR) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 169 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_tmS : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C2_gt hp_B0_C2_gt chk_B0_C2_gt
  simp only [hn_B0_C2_gt, hp_B0_C2_gt, m_B0_C2_WR, m_B0_C2_b2, m_B0_C2_dm, m_B0_C2_s, m_B0_C2_sMB, m_B0_C2_t, m_B0_C2_tmS, m_B0_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 12 18 2 16 1 30 h_WR, ev_m a b dt e3 zp b2 63 83 86 43 5 169 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp tmS 32 40 31 24 2 71 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C2_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 12 * a + 18 * b + 2 * dt + 16 * e3 + 1 * zp + 30 = WR) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 169 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C2_glo hp_B0_C2_glo chk_B0_C2_glo
  simp only [hn_B0_C2_glo, hp_B0_C2_glo, m_B0_C2_WR, m_B0_C2_b2, m_B0_C2_dm, m_B0_C2_s, m_B0_C2_sMB, m_B0_C2_t, m_B0_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 12 18 2 16 1 30 h_WR, ev_m a b dt e3 zp b2 63 83 86 43 5 169 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C2_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 169 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_tmS : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C2_hqt hp_B0_C2_hqt chk_B0_C2_hqt
  simp only [hn_B0_C2_hqt, hp_B0_C2_hqt, m_B0_C2_Mt1, m_B0_C2_UB, m_B0_C2_WRdt, m_B0_C2_b2, m_B0_C2_dm, m_B0_C2_s, m_B0_C2_t, m_B0_C2_tmS, m_B0_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 169 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp tmS 32 40 31 24 2 71 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C2_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 169 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C2_hqlo hp_B0_C2_hqlo chk_B0_C2_hqlo
  simp only [hn_B0_C2_hqlo, hp_B0_C2_hqlo, m_B0_C2_Mt1, m_B0_C2_UB, m_B0_C2_WRdt, m_B0_C2_b2, m_B0_C2_dm, m_B0_C2_s, m_B0_C2_sMB, m_B0_C2_t, m_B0_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 169 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C2_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 169 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_tmS : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B0_C2_hat hp_B0_C2_hat chk_B0_C2_hat
  simp only [hn_B0_C2_hat, hp_B0_C2_hat, m_B0_C2_Mt1, m_B0_C2_UB, m_B0_C2_WRdt, m_B0_C2_b2, m_B0_C2_dm, m_B0_C2_s, m_B0_C2_t, m_B0_C2_tmS, m_B0_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 169 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp tmS 32 40 31 24 2 71 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C2_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 169 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B0_C2_halo hp_B0_C2_halo chk_B0_C2_halo
  simp only [hn_B0_C2_halo, hp_B0_C2_halo, m_B0_C2_Mt1, m_B0_C2_UB, m_B0_C2_WRdt, m_B0_C2_b2, m_B0_C2_dm, m_B0_C2_s, m_B0_C2_sMB, m_B0_C2_t, m_B0_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 169 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C3a_Mt1 : P5 → P5 := mulLin5 43 55 55 19 3 110
def m_B0_C3a_UB : P5 → P5 := mulLin5 3 4 0 0 0 5
def m_B0_C3a_WR : P5 → P5 := mulLin5 19 23 2 16 1 50
def m_B0_C3a_WRdt : P5 → P5 := mulLin5 19 23 18 16 1 74
def m_B0_C3a_b2 : P5 → P5 := mulLin5 83 103 86 43 5 189
def m_B0_C3a_dm : P5 → P5 := mulLin5 49 52 86 43 5 138
def m_B0_C3a_s : P5 → P5 := mulLin5 60 72 55 19 3 144
def m_B0_C3a_sMB : P5 → P5 := mulLin5 103 127 110 38 6 254
def m_B0_C3a_t : P5 → P5 := mulLin5 40 48 31 24 2 96
def m_B0_C3a_tmS : P5 → P5 := mulLin5 40 48 31 24 2 79
def m_B0_C3a_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B0_C3a_gt : P5 := (add5 (add5 (fsc5 68 (m_B0_C3a_WR (m_B0_C3a_b2 (m_B0_C3a_s one5)))) (fsc5 544 (m_B0_C3a_b2 (m_B0_C3a_sMB (m_B0_C3a_vB one5))))) (fsc5 96 (m_B0_C3a_b2 (m_B0_C3a_t (m_B0_C3a_tmS (m_B0_C3a_vB one5))))))
def hp_B0_C3a_gt : P5 := (add5 (fsc5 4 (m_B0_C3a_WR (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_t one5))))) (fsc5 32 (m_B0_C3a_dm (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_vB one5))))))
theorem chk_B0_C3a_gt : le5 hn_B0_C3a_gt hp_B0_C3a_gt = true := by rfl
def hn_B0_C3a_glo : P5 := (add5 (add5 (fsc5 272 (m_B0_C3a_WR (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_s (m_B0_C3a_s one5)))))) (fsc5 2176 (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_vB one5))))))) (fsc5 96 (m_B0_C3a_b2 (m_B0_C3a_sMB (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_t (m_B0_C3a_vB one5))))))))
def hp_B0_C3a_glo : P5 := (add5 (add5 (fsc5 3264 (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_vB one5)))))) (fsc5 8 (m_B0_C3a_WR (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_t one5)))))))) (fsc5 64 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_vB one5))))))))
theorem chk_B0_C3a_glo : le5 hn_B0_C3a_glo hp_B0_C3a_glo = true := by rfl
def hn_B0_C3a_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s one5))))) (fsc5 3264 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_t (m_B0_C3a_vB one5))))))) (fsc5 19652 (m_B0_C3a_UB (m_B0_C3a_WRdt (m_B0_C3a_b2 (m_B0_C3a_tmS (m_B0_C3a_vB one5)))))))
def hp_B0_C3a_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_vB one5))))) (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_t one5))))))) (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_dm (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_t one5)))))))
theorem chk_B0_C3a_hqt : le5 hn_B0_C3a_hqt hp_B0_C3a_hqt = true := by rfl
def hn_B0_C3a_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_s one5)))))) (fsc5 3264 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_vB one5)))))))) (fsc5 19652 (m_B0_C3a_UB (m_B0_C3a_WRdt (m_B0_C3a_b2 (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_vB one5))))))))
def hp_B0_C3a_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_s (m_B0_C3a_vB one5)))))) (fsc5 668168 (m_B0_C3a_UB (m_B0_C3a_WRdt (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_vB one5))))))) (add5 (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_t one5))))))) (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_dm (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_t one5)))))))))
theorem chk_B0_C3a_hqlo : le5 hn_B0_C3a_hqlo hp_B0_C3a_hqlo = true := by rfl
def hn_B0_C3a_hat : P5 := (add5 (add5 (fsc5 3264 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s one5))))) (fsc5 3264 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_t (m_B0_C3a_vB one5))))))) (fsc5 19652 (m_B0_C3a_UB (m_B0_C3a_WRdt (m_B0_C3a_b2 (m_B0_C3a_tmS (m_B0_C3a_vB one5)))))))
def hp_B0_C3a_hat : P5 := (add5 (add5 (fsc5 55488 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_vB one5))))) (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_t one5))))))) (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_dm (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_t one5)))))))
theorem chk_B0_C3a_hat : le5 hn_B0_C3a_hat hp_B0_C3a_hat = true := by rfl
def hn_B0_C3a_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_s one5)))))) (fsc5 3264 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_vB one5)))))))) (fsc5 19652 (m_B0_C3a_UB (m_B0_C3a_WRdt (m_B0_C3a_b2 (m_B0_C3a_sMB (m_B0_C3a_t (m_B0_C3a_vB one5))))))))
def hp_B0_C3a_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_vB one5)))))) (fsc5 668168 (m_B0_C3a_UB (m_B0_C3a_WRdt (m_B0_C3a_b2 (m_B0_C3a_s (m_B0_C3a_vB one5))))))) (add5 (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_b2 (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_t one5))))))) (fsc5 48 (m_B0_C3a_Mt1 (m_B0_C3a_dm (m_B0_C3a_dm (m_B0_C3a_s (m_B0_C3a_sMB (m_B0_C3a_t one5)))))))))
theorem chk_B0_C3a_halo : le5 hn_B0_C3a_halo hp_B0_C3a_halo = true := by rfl

theorem cert_B0_C3a_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 19 * a + 23 * b + 2 * dt + 16 * e3 + 1 * zp + 50 = WR) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 189 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_tmS : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C3a_gt hp_B0_C3a_gt chk_B0_C3a_gt
  simp only [hn_B0_C3a_gt, hp_B0_C3a_gt, m_B0_C3a_WR, m_B0_C3a_b2, m_B0_C3a_dm, m_B0_C3a_s, m_B0_C3a_sMB, m_B0_C3a_t, m_B0_C3a_tmS, m_B0_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 19 23 2 16 1 50 h_WR, ev_m a b dt e3 zp b2 83 103 86 43 5 189 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp tmS 40 48 31 24 2 79 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3a_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 19 * a + 23 * b + 2 * dt + 16 * e3 + 1 * zp + 50 = WR) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 189 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C3a_glo hp_B0_C3a_glo chk_B0_C3a_glo
  simp only [hn_B0_C3a_glo, hp_B0_C3a_glo, m_B0_C3a_WR, m_B0_C3a_b2, m_B0_C3a_dm, m_B0_C3a_s, m_B0_C3a_sMB, m_B0_C3a_t, m_B0_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 19 23 2 16 1 50 h_WR, ev_m a b dt e3 zp b2 83 103 86 43 5 189 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3a_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 189 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_tmS : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C3a_hqt hp_B0_C3a_hqt chk_B0_C3a_hqt
  simp only [hn_B0_C3a_hqt, hp_B0_C3a_hqt, m_B0_C3a_Mt1, m_B0_C3a_UB, m_B0_C3a_WRdt, m_B0_C3a_b2, m_B0_C3a_dm, m_B0_C3a_s, m_B0_C3a_t, m_B0_C3a_tmS, m_B0_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 189 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp tmS 40 48 31 24 2 79 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3a_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 189 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C3a_hqlo hp_B0_C3a_hqlo chk_B0_C3a_hqlo
  simp only [hn_B0_C3a_hqlo, hp_B0_C3a_hqlo, m_B0_C3a_Mt1, m_B0_C3a_UB, m_B0_C3a_WRdt, m_B0_C3a_b2, m_B0_C3a_dm, m_B0_C3a_s, m_B0_C3a_sMB, m_B0_C3a_t, m_B0_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 189 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3a_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 189 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_tmS : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B0_C3a_hat hp_B0_C3a_hat chk_B0_C3a_hat
  simp only [hn_B0_C3a_hat, hp_B0_C3a_hat, m_B0_C3a_Mt1, m_B0_C3a_UB, m_B0_C3a_WRdt, m_B0_C3a_b2, m_B0_C3a_dm, m_B0_C3a_s, m_B0_C3a_t, m_B0_C3a_tmS, m_B0_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 189 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp tmS 40 48 31 24 2 79 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3a_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 189 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B0_C3a_halo hp_B0_C3a_halo chk_B0_C3a_halo
  simp only [hn_B0_C3a_halo, hp_B0_C3a_halo, m_B0_C3a_Mt1, m_B0_C3a_UB, m_B0_C3a_WRdt, m_B0_C3a_b2, m_B0_C3a_dm, m_B0_C3a_s, m_B0_C3a_sMB, m_B0_C3a_t, m_B0_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 189 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B0_C3b_Mt1 : P5 → P5 := mulLin5 55 12 55 19 3 122
def m_B0_C3b_UB : P5 → P5 := mulLin5 4 1 0 0 0 6
def m_B0_C3b_WR : P5 → P5 := mulLin5 23 3 2 16 1 77
def m_B0_C3b_WRdt : P5 → P5 := mulLin5 23 3 18 16 1 101
def m_B0_C3b_b2 : P5 → P5 := mulLin5 103 20 86 43 5 209
def m_B0_C3b_dm : P5 → P5 := mulLin5 52 3 86 43 5 141
def m_B0_C3b_s : P5 → P5 := mulLin5 72 12 55 19 3 156
def m_B0_C3b_sMB : P5 → P5 := mulLin5 127 24 110 38 6 278
def m_B0_C3b_t : P5 → P5 := mulLin5 48 8 31 24 2 104
def m_B0_C3b_tmS : P5 → P5 := mulLin5 48 8 31 24 2 87
def m_B0_C3b_vB : P5 → P5 := mulLin5 1 0 0 0 0 2

def hn_B0_C3b_gt : P5 := (add5 (add5 (fsc5 68 (m_B0_C3b_WR (m_B0_C3b_b2 (m_B0_C3b_s one5)))) (fsc5 544 (m_B0_C3b_b2 (m_B0_C3b_sMB (m_B0_C3b_vB one5))))) (fsc5 96 (m_B0_C3b_b2 (m_B0_C3b_t (m_B0_C3b_tmS (m_B0_C3b_vB one5))))))
def hp_B0_C3b_gt : P5 := (add5 (fsc5 4 (m_B0_C3b_WR (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_t one5))))) (fsc5 32 (m_B0_C3b_dm (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_vB one5))))))
theorem chk_B0_C3b_gt : le5 hn_B0_C3b_gt hp_B0_C3b_gt = true := by rfl
def hn_B0_C3b_glo : P5 := (add5 (add5 (fsc5 272 (m_B0_C3b_WR (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_s (m_B0_C3b_s one5)))))) (fsc5 2176 (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_vB one5))))))) (fsc5 96 (m_B0_C3b_b2 (m_B0_C3b_sMB (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_t (m_B0_C3b_vB one5))))))))
def hp_B0_C3b_glo : P5 := (add5 (add5 (fsc5 3264 (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_vB one5)))))) (fsc5 8 (m_B0_C3b_WR (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_t one5)))))))) (fsc5 64 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_vB one5))))))))
theorem chk_B0_C3b_glo : le5 hn_B0_C3b_glo hp_B0_C3b_glo = true := by rfl
def hn_B0_C3b_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s one5))))) (fsc5 3264 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_t (m_B0_C3b_vB one5))))))) (fsc5 19652 (m_B0_C3b_UB (m_B0_C3b_WRdt (m_B0_C3b_b2 (m_B0_C3b_tmS (m_B0_C3b_vB one5)))))))
def hp_B0_C3b_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_vB one5))))) (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_t one5))))))) (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_dm (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_t one5)))))))
theorem chk_B0_C3b_hqt : le5 hn_B0_C3b_hqt hp_B0_C3b_hqt = true := by rfl
def hn_B0_C3b_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_s one5)))))) (fsc5 3264 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_vB one5)))))))) (fsc5 19652 (m_B0_C3b_UB (m_B0_C3b_WRdt (m_B0_C3b_b2 (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_vB one5))))))))
def hp_B0_C3b_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_s (m_B0_C3b_vB one5)))))) (fsc5 668168 (m_B0_C3b_UB (m_B0_C3b_WRdt (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_vB one5))))))) (add5 (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_t one5))))))) (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_dm (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_t one5)))))))))
theorem chk_B0_C3b_hqlo : le5 hn_B0_C3b_hqlo hp_B0_C3b_hqlo = true := by rfl
def hn_B0_C3b_hat : P5 := (add5 (add5 (fsc5 3264 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s one5))))) (fsc5 3264 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_t (m_B0_C3b_vB one5))))))) (fsc5 19652 (m_B0_C3b_UB (m_B0_C3b_WRdt (m_B0_C3b_b2 (m_B0_C3b_tmS (m_B0_C3b_vB one5)))))))
def hp_B0_C3b_hat : P5 := (add5 (add5 (fsc5 55488 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_vB one5))))) (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_t one5))))))) (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_dm (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_t one5)))))))
theorem chk_B0_C3b_hat : le5 hn_B0_C3b_hat hp_B0_C3b_hat = true := by rfl
def hn_B0_C3b_halo : P5 := (add5 (add5 (fsc5 6528 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_s one5)))))) (fsc5 3264 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_vB one5)))))))) (fsc5 19652 (m_B0_C3b_UB (m_B0_C3b_WRdt (m_B0_C3b_b2 (m_B0_C3b_sMB (m_B0_C3b_t (m_B0_C3b_vB one5))))))))
def hp_B0_C3b_halo : P5 := (add5 (add5 (fsc5 110976 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_vB one5)))))) (fsc5 668168 (m_B0_C3b_UB (m_B0_C3b_WRdt (m_B0_C3b_b2 (m_B0_C3b_s (m_B0_C3b_vB one5))))))) (add5 (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_b2 (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_t one5))))))) (fsc5 48 (m_B0_C3b_Mt1 (m_B0_C3b_dm (m_B0_C3b_dm (m_B0_C3b_s (m_B0_C3b_sMB (m_B0_C3b_t one5)))))))))
theorem chk_B0_C3b_halo : le5 hn_B0_C3b_halo hp_B0_C3b_halo = true := by rfl

theorem cert_B0_C3b_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 23 * a + 3 * b + 2 * dt + 16 * e3 + 1 * zp + 77 = WR) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 209 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_tmS : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C3b_gt hp_B0_C3b_gt chk_B0_C3b_gt
  simp only [hn_B0_C3b_gt, hp_B0_C3b_gt, m_B0_C3b_WR, m_B0_C3b_b2, m_B0_C3b_dm, m_B0_C3b_s, m_B0_C3b_sMB, m_B0_C3b_t, m_B0_C3b_tmS, m_B0_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 23 3 2 16 1 77 h_WR, ev_m a b dt e3 zp b2 103 20 86 43 5 209 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp tmS 48 8 31 24 2 87 h_tmS, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3b_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 23 * a + 3 * b + 2 * dt + 16 * e3 + 1 * zp + 77 = WR) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 209 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B0_C3b_glo hp_B0_C3b_glo chk_B0_C3b_glo
  simp only [hn_B0_C3b_glo, hp_B0_C3b_glo, m_B0_C3b_WR, m_B0_C3b_b2, m_B0_C3b_dm, m_B0_C3b_s, m_B0_C3b_sMB, m_B0_C3b_t, m_B0_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 23 3 2 16 1 77 h_WR, ev_m a b dt e3 zp b2 103 20 86 43 5 209 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3b_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 209 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_tmS : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C3b_hqt hp_B0_C3b_hqt chk_B0_C3b_hqt
  simp only [hn_B0_C3b_hqt, hp_B0_C3b_hqt, m_B0_C3b_Mt1, m_B0_C3b_UB, m_B0_C3b_WRdt, m_B0_C3b_b2, m_B0_C3b_dm, m_B0_C3b_s, m_B0_C3b_t, m_B0_C3b_tmS, m_B0_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 209 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp tmS 48 8 31 24 2 87 h_tmS, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3b_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 209 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dm + dm * dm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B0_C3b_hqlo hp_B0_C3b_hqlo chk_B0_C3b_hqlo
  simp only [hn_B0_C3b_hqlo, hp_B0_C3b_hqlo, m_B0_C3b_Mt1, m_B0_C3b_UB, m_B0_C3b_WRdt, m_B0_C3b_b2, m_B0_C3b_dm, m_B0_C3b_s, m_B0_C3b_sMB, m_B0_C3b_t, m_B0_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 209 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3b_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 209 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_tmS : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B0_C3b_hat hp_B0_C3b_hat chk_B0_C3b_hat
  simp only [hn_B0_C3b_hat, hp_B0_C3b_hat, m_B0_C3b_Mt1, m_B0_C3b_UB, m_B0_C3b_WRdt, m_B0_C3b_b2, m_B0_C3b_dm, m_B0_C3b_s, m_B0_C3b_t, m_B0_C3b_tmS, m_B0_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 209 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp tmS 48 8 31 24 2 87 h_tmS, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B0_C3b_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 209 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B0_C3b_halo hp_B0_C3b_halo chk_B0_C3b_halo
  simp only [hn_B0_C3b_halo, hp_B0_C3b_halo, m_B0_C3b_Mt1, m_B0_C3b_UB, m_B0_C3b_WRdt, m_B0_C3b_b2, m_B0_C3b_dm, m_B0_C3b_s, m_B0_C3b_sMB, m_B0_C3b_t, m_B0_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 209 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_Mt1 : P5 → P5 := mulLin5 19 12 55 19 3 86
def m_B1_UB : P5 → P5 := mulLin5 1 1 0 0 0 3
def m_B1_WL : P5 → P5 := mulLin5 5 3 2 10 1 10
def m_B1_WLdt : P5 → P5 := mulLin5 5 3 18 10 1 34
def m_B1_Y : P5 → P5 := mulLin5 19 12 55 19 3 103
def m_B1_b2 : P5 → P5 := mulLin5 43 20 86 43 5 132
def m_B1_dm : P5 → P5 := mulLin5 43 3 86 43 5 132
def m_B1_dmm : P5 → P5 := mulLin5 43 3 86 43 5 115
def m_B1_dp : P5 → P5 := mulLin5 43 3 86 43 5 149
def m_B1_linL : P5 → P5 := mulLin5 30 56 200 100 10 160
def m_B1_s : P5 → P5 := mulLin5 36 12 55 19 3 120
def m_B1_sMB : P5 → P5 := mulLin5 55 24 110 38 6 206
def m_B1_t : P5 → P5 := mulLin5 24 8 31 24 2 80
def m_B1_tmS : P5 → P5 := mulLin5 24 8 31 24 2 63
def m_B1_vB : P5 → P5 := mulLin5 1 0 0 0 0 2
def m_B1_w : P5 → P5 := mulLin5 86 23 172 86 10 281

def hn_B1_b2pos : P5 := one5
def hp_B1_b2pos : P5 := (m_B1_b2 one5)
theorem chk_B1_b2pos : le5 hn_B1_b2pos hp_B1_b2pos = true := by rfl
def hn_B1_dm_eps : P5 := one5
def hp_B1_dm_eps : P5 := (m_B1_dmm one5)
theorem chk_B1_dm_eps : le5 hn_B1_dm_eps hp_B1_dm_eps = true := by rfl
def hn_B1_D1t : P5 := one5
def hp_B1_D1t : P5 := (fsc5 4 (m_B1_b2 (m_B1_tmS one5)))
theorem chk_B1_D1t : le5 hn_B1_D1t hp_B1_D1t = true := by rfl
def hn_B1_S1t : P5 := (add5 one5 (fsc5 68 (m_B1_b2 one5)))
def hp_B1_S1t : P5 := (fsc5 4 (m_B1_dmm (m_B1_t one5)))
theorem chk_B1_S1t : le5 hn_B1_S1t hp_B1_S1t = true := by rfl
def hn_B1_bqt : P5 := (add5 (add5 one5 (fsc5 68 (m_B1_b2 (m_B1_dm one5)))) (fsc5 68 (m_B1_b2 (m_B1_t (m_B1_vB one5)))))
def hp_B1_bqt : P5 := (add5 (add5 (fsc5 1156 (m_B1_b2 (m_B1_vB one5))) (m_B1_b2 (m_B1_dp (m_B1_t one5)))) (m_B1_dmm (m_B1_dmm (m_B1_t one5))))
theorem chk_B1_bqt : le5 hn_B1_bqt hp_B1_bqt = true := by rfl
def hn_B1_bat : P5 := (add5 (add5 one5 (fsc5 68 (m_B1_b2 (m_B1_dm (m_B1_s one5))))) (fsc5 68 (m_B1_b2 (m_B1_dm (m_B1_t (m_B1_vB one5))))))
def hp_B1_bat : P5 := (add5 (add5 (fsc5 1156 (m_B1_b2 (m_B1_dm (m_B1_vB one5)))) (m_B1_b2 (m_B1_dp (m_B1_s (m_B1_t one5))))) (m_B1_dmm (m_B1_dmm (m_B1_s (m_B1_t one5)))))
theorem chk_B1_bat : le5 hn_B1_bat hp_B1_bat = true := by rfl
def hn_B1_tailt : P5 := (add5 (fsc5 68 (m_B1_b2 (m_B1_s one5))) (fsc5 68 (m_B1_b2 (m_B1_tmS (m_B1_vB one5)))))
def hp_B1_tailt : P5 := (fsc5 4 (m_B1_dmm (m_B1_s (m_B1_t one5))))
theorem chk_B1_tailt : le5 hn_B1_tailt hp_B1_tailt = true := by rfl
def hn_B1_BrL_D1 : P5 := (add5 one5 (fsc5 68 (m_B1_b2 (m_B1_s one5))))
def hp_B1_BrL_D1 : P5 := (fsc5 4 (m_B1_Y (m_B1_b2 (m_B1_t one5))))
theorem chk_B1_BrL_D1 : le5 hn_B1_BrL_D1 hp_B1_BrL_D1 = true := by rfl
def hn_B1_BrL_S1 : P5 := (add5 one5 (fsc5 68 (m_B1_b2 (m_B1_s one5))))
def hp_B1_BrL_S1 : P5 := (fsc5 4 (m_B1_Y (m_B1_dmm (m_B1_t one5))))
theorem chk_B1_BrL_S1 : le5 hn_B1_BrL_S1 hp_B1_BrL_S1 = true := by rfl
def hn_B1_BrL_wj : P5 := (fsc5 17 (m_B1_s (m_B1_w one5)))
def hp_B1_BrL_wj : P5 := (m_B1_Y (m_B1_dm (m_B1_t one5)))
theorem chk_B1_BrL_wj : le5 hn_B1_BrL_wj hp_B1_BrL_wj = true := by rfl
def hn_B1_BrL_bqlo : P5 := (add5 (add5 one5 (fsc5 68 (m_B1_b2 (m_B1_dm (m_B1_s one5))))) (fsc5 68 (m_B1_Y (m_B1_b2 (m_B1_t (m_B1_vB one5))))))
def hp_B1_BrL_bqlo : P5 := (add5 (add5 (fsc5 1156 (m_B1_b2 (m_B1_s (m_B1_vB one5)))) (m_B1_Y (m_B1_b2 (m_B1_dp (m_B1_t one5))))) (m_B1_Y (m_B1_dmm (m_B1_dmm (m_B1_t one5)))))
theorem chk_B1_BrL_bqlo : le5 hn_B1_BrL_bqlo hp_B1_BrL_bqlo = true := by rfl
def hn_B1_BrL_balo : P5 := (add5 (add5 one5 (fsc5 68 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_s one5)))))) (fsc5 68 (m_B1_Y (m_B1_b2 (m_B1_dm (m_B1_t (m_B1_vB one5)))))))
def hp_B1_BrL_balo : P5 := (add5 (add5 (fsc5 1156 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_vB one5))))) (m_B1_Y (m_B1_b2 (m_B1_dp (m_B1_s (m_B1_t one5)))))) (m_B1_Y (m_B1_dmm (m_B1_dmm (m_B1_s (m_B1_t one5))))))
theorem chk_B1_BrL_balo : le5 hn_B1_BrL_balo hp_B1_BrL_balo = true := by rfl
def hn_B1_BrL_taillo : P5 := (add5 (fsc5 68 (m_B1_b2 (m_B1_s (m_B1_s one5)))) (fsc5 68 (m_B1_Y (m_B1_b2 (m_B1_t (m_B1_vB one5))))))
def hp_B1_BrL_taillo : P5 := (add5 (fsc5 1156 (m_B1_b2 (m_B1_s (m_B1_vB one5)))) (fsc5 4 (m_B1_Y (m_B1_dmm (m_B1_s (m_B1_t one5))))))
theorem chk_B1_BrL_taillo : le5 hn_B1_BrL_taillo hp_B1_BrL_taillo = true := by rfl
def hn_B1_BrL_gt : P5 := (add5 (add5 (fsc5 1088 (m_B1_Mt1 (m_B1_b2 (m_B1_vB one5)))) (fsc5 68 (m_B1_WL (m_B1_b2 (m_B1_sMB one5))))) (fsc5 96 (m_B1_b2 (m_B1_t (m_B1_tmS (m_B1_vB one5))))))
def hp_B1_BrL_gt : P5 := (add5 (fsc5 64 (m_B1_Mt1 (m_B1_dmm (m_B1_t (m_B1_vB one5))))) (fsc5 4 (m_B1_WL (m_B1_dmm (m_B1_sMB (m_B1_t one5))))))
theorem chk_B1_BrL_gt : le5 hn_B1_BrL_gt hp_B1_BrL_gt = true := by rfl
def hn_B1_BrL_glo : P5 := (add5 (add5 (fsc5 1088 (m_B1_Mt1 (m_B1_b2 (m_B1_s (m_B1_s (m_B1_vB one5)))))) (fsc5 68 (m_B1_WL (m_B1_b2 (m_B1_s (m_B1_s (m_B1_sMB one5))))))) (fsc5 96 (m_B1_Y (m_B1_Y (m_B1_b2 (m_B1_t (m_B1_t (m_B1_vB one5))))))))
def hp_B1_BrL_glo : P5 := (add5 (add5 (fsc5 1632 (m_B1_Y (m_B1_b2 (m_B1_s (m_B1_t (m_B1_vB one5)))))) (fsc5 64 (m_B1_Mt1 (m_B1_Y (m_B1_dmm (m_B1_s (m_B1_t (m_B1_vB one5)))))))) (fsc5 4 (m_B1_WL (m_B1_Y (m_B1_dmm (m_B1_s (m_B1_sMB (m_B1_t one5))))))))
theorem chk_B1_BrL_glo : le5 hn_B1_BrL_glo hp_B1_BrL_glo = true := by rfl
def hn_B1_BrL_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B1_Mt1 (m_B1_b2 (m_B1_dm (m_B1_sMB one5))))) (fsc5 3264 (m_B1_Mt1 (m_B1_b2 (m_B1_sMB (m_B1_t (m_B1_vB one5))))))) (fsc5 19652 (m_B1_UB (m_B1_WLdt (m_B1_b2 (m_B1_tmS (m_B1_vB one5)))))))
def hp_B1_BrL_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B1_Mt1 (m_B1_b2 (m_B1_sMB (m_B1_vB one5))))) (fsc5 48 (m_B1_Mt1 (m_B1_b2 (m_B1_dp (m_B1_sMB (m_B1_t one5))))))) (fsc5 48 (m_B1_Mt1 (m_B1_dmm (m_B1_dmm (m_B1_sMB (m_B1_t one5)))))))
theorem chk_B1_BrL_hqt : le5 hn_B1_BrL_hqt hp_B1_BrL_hqt = true := by rfl
def hn_B1_BrL_hqlo : P5 := (add5 (add5 (fsc5 3264 (m_B1_Mt1 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_sMB one5)))))) (fsc5 3264 (m_B1_Mt1 (m_B1_Y (m_B1_b2 (m_B1_sMB (m_B1_t (m_B1_vB one5)))))))) (fsc5 19652 (m_B1_UB (m_B1_WLdt (m_B1_Y (m_B1_b2 (m_B1_t (m_B1_vB one5))))))))
def hp_B1_BrL_hqlo : P5 := (add5 (add5 (fsc5 55488 (m_B1_Mt1 (m_B1_b2 (m_B1_s (m_B1_sMB (m_B1_vB one5)))))) (fsc5 334084 (m_B1_UB (m_B1_WLdt (m_B1_b2 (m_B1_s (m_B1_vB one5))))))) (add5 (fsc5 48 (m_B1_Mt1 (m_B1_Y (m_B1_b2 (m_B1_dp (m_B1_sMB (m_B1_t one5))))))) (fsc5 48 (m_B1_Mt1 (m_B1_Y (m_B1_dmm (m_B1_dmm (m_B1_sMB (m_B1_t one5)))))))))
theorem chk_B1_BrL_hqlo : le5 hn_B1_BrL_hqlo hp_B1_BrL_hqlo = true := by rfl
def hn_B1_BrL_hat : P5 := (add5 (add5 (fsc5 3264 (m_B1_Mt1 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_sMB one5)))))) (fsc5 3264 (m_B1_Mt1 (m_B1_b2 (m_B1_dm (m_B1_sMB (m_B1_t (m_B1_vB one5)))))))) (fsc5 19652 (m_B1_UB (m_B1_WLdt (m_B1_b2 (m_B1_s (m_B1_tmS (m_B1_vB one5))))))))
def hp_B1_BrL_hat : P5 := (add5 (add5 (fsc5 55488 (m_B1_Mt1 (m_B1_b2 (m_B1_dm (m_B1_sMB (m_B1_vB one5)))))) (fsc5 48 (m_B1_Mt1 (m_B1_b2 (m_B1_dp (m_B1_s (m_B1_sMB (m_B1_t one5)))))))) (fsc5 48 (m_B1_Mt1 (m_B1_dmm (m_B1_dmm (m_B1_s (m_B1_sMB (m_B1_t one5))))))))
theorem chk_B1_BrL_hat : le5 hn_B1_BrL_hat hp_B1_BrL_hat = true := by rfl
def hn_B1_BrL_b2b : P5 := (fsc5 289 (m_B1_UB (m_B1_WLdt one5)))
def hp_B1_BrL_b2b : P5 := (m_B1_linL (m_B1_sMB one5))
theorem chk_B1_BrL_b2b : le5 hn_B1_BrL_b2b hp_B1_BrL_b2b = true := by rfl
def hn_B1_BrL_b1alo : P5 := (add5 (add5 (fsc5 3264 (m_B1_Mt1 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_s one5)))))) (fsc5 3264 (m_B1_Mt1 (m_B1_Y (m_B1_b2 (m_B1_dm (m_B1_t (m_B1_vB one5)))))))) (fsc5 68 (m_B1_Y (m_B1_b2 (m_B1_linL (m_B1_s (m_B1_t (m_B1_vB one5))))))))
def hp_B1_BrL_b1alo : P5 := (add5 (add5 (fsc5 55488 (m_B1_Mt1 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_vB one5)))))) (fsc5 1156 (m_B1_b2 (m_B1_linL (m_B1_s (m_B1_s (m_B1_vB one5))))))) (add5 (fsc5 48 (m_B1_Mt1 (m_B1_Y (m_B1_b2 (m_B1_dp (m_B1_s (m_B1_t one5))))))) (fsc5 48 (m_B1_Mt1 (m_B1_Y (m_B1_dmm (m_B1_dmm (m_B1_s (m_B1_t one5)))))))))
theorem chk_B1_BrL_b1alo : le5 hn_B1_BrL_b1alo hp_B1_BrL_b1alo = true := by rfl
def hn_B1_BrR_D1 : P5 := (add5 one5 (fsc5 136 (m_B1_b2 (m_B1_s one5))))
def hp_B1_BrR_D1 : P5 := (fsc5 4 (m_B1_b2 (m_B1_sMB (m_B1_t one5))))
theorem chk_B1_BrR_D1 : le5 hn_B1_BrR_D1 hp_B1_BrR_D1 = true := by rfl
def hn_B1_BrR_S1 : P5 := (add5 one5 (fsc5 136 (m_B1_b2 (m_B1_s one5))))
def hp_B1_BrR_S1 : P5 := (fsc5 4 (m_B1_dmm (m_B1_sMB (m_B1_t one5))))
theorem chk_B1_BrR_S1 : le5 hn_B1_BrR_S1 hp_B1_BrR_S1 = true := by rfl
def hn_B1_BrR_wj : P5 := (fsc5 34 (m_B1_s (m_B1_w one5)))
def hp_B1_BrR_wj : P5 := (m_B1_dm (m_B1_sMB (m_B1_t one5)))
theorem chk_B1_BrR_wj : le5 hn_B1_BrR_wj hp_B1_BrR_wj = true := by rfl
def hn_B1_BrR_bqlo : P5 := (add5 (add5 one5 (fsc5 136 (m_B1_b2 (m_B1_dm (m_B1_s one5))))) (fsc5 68 (m_B1_b2 (m_B1_sMB (m_B1_t (m_B1_vB one5))))))
def hp_B1_BrR_bqlo : P5 := (add5 (add5 (fsc5 2312 (m_B1_b2 (m_B1_s (m_B1_vB one5)))) (m_B1_b2 (m_B1_dp (m_B1_sMB (m_B1_t one5))))) (m_B1_dmm (m_B1_dmm (m_B1_sMB (m_B1_t one5)))))
theorem chk_B1_BrR_bqlo : le5 hn_B1_BrR_bqlo hp_B1_BrR_bqlo = true := by rfl
def hn_B1_BrR_balo : P5 := (add5 (add5 one5 (fsc5 136 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_s one5)))))) (fsc5 68 (m_B1_b2 (m_B1_dm (m_B1_sMB (m_B1_t (m_B1_vB one5)))))))
def hp_B1_BrR_balo : P5 := (add5 (add5 (fsc5 2312 (m_B1_b2 (m_B1_dm (m_B1_s (m_B1_vB one5))))) (m_B1_b2 (m_B1_dp (m_B1_s (m_B1_sMB (m_B1_t one5)))))) (m_B1_dmm (m_B1_dmm (m_B1_s (m_B1_sMB (m_B1_t one5))))))
theorem chk_B1_BrR_balo : le5 hn_B1_BrR_balo hp_B1_BrR_balo = true := by rfl
def hn_B1_BrR_taillo : P5 := (add5 (fsc5 136 (m_B1_b2 (m_B1_s (m_B1_s one5)))) (fsc5 68 (m_B1_b2 (m_B1_sMB (m_B1_t (m_B1_vB one5))))))
def hp_B1_BrR_taillo : P5 := (add5 (fsc5 2312 (m_B1_b2 (m_B1_s (m_B1_vB one5)))) (fsc5 4 (m_B1_dmm (m_B1_s (m_B1_sMB (m_B1_t one5))))))
theorem chk_B1_BrR_taillo : le5 hn_B1_BrR_taillo hp_B1_BrR_taillo = true := by rfl

theorem cert_B1_b2pos (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) :
    1 ≤ (b2 : Int) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_b2pos hp_B1_b2pos chk_B1_b2pos
  simp only [hn_B1_b2pos, hp_B1_b2pos, m_B1_b2, one5, ev5_c5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B1_dm_eps (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dmm : Nat) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) :
    1 ≤ (dmm : Int) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_dm_eps hp_B1_dm_eps chk_B1_dm_eps
  simp only [hn_B1_dm_eps, hp_B1_dm_eps, m_B1_dmm, one5, ev5_c5, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B1_D1t (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (tmS : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) :
    1 ≤ 4 * (b2 : Int) * tmS := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_D1t hp_B1_D1t chk_B1_D1t
  simp only [hn_B1_D1t, hp_B1_D1t, m_B1_b2, m_B1_tmS, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B1_S1t (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dmm : Nat) (t : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (dmm : Int) * t - 68 * b2 := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_S1t hp_B1_S1t chk_B1_S1t
  simp only [hn_B1_S1t, hp_B1_S1t, m_B1_b2, m_B1_dmm, m_B1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_bqt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_bqt hp_B1_bqt chk_B1_bqt
  simp only [hn_B1_bqt, hp_B1_bqt, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_bat (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_bat hp_B1_bat chk_B1_bat
  simp only [hn_B1_bat, hp_B1_bat, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_s, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_tailt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    17 * (4 * (b2 : Int) * tmS) * vB ≤ (s : Int) * (4 * dmm * t - 68 * b2) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_tailt hp_B1_tailt chk_B1_tailt
  simp only [hn_B1_tailt, hp_B1_tailt, m_B1_b2, m_B1_dmm, m_B1_s, m_B1_t, m_B1_tmS, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_D1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (s : Nat) (t : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (b2 : Int) * (t * Y) - 68 * b2 * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_D1 hp_B1_BrL_D1 chk_B1_BrL_D1
  simp only [hn_B1_BrL_D1, hp_B1_BrL_D1, m_B1_Y, m_B1_b2, m_B1_s, m_B1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_S1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (t : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (dmm : Int) * (t * Y) - 68 * b2 * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_S1 hp_B1_BrL_S1 chk_B1_BrL_S1
  simp only [hn_B1_BrL_S1, hp_B1_BrL_S1, m_B1_Y, m_B1_b2, m_B1_dmm, m_B1_s, m_B1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_wj (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (dm : Nat) (s : Nat) (t : Nat) (w : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_w : 86 * x0 + 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 281 = w) :
    17 * (w : Int) * s ≤ t * Y * dm := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_wj hp_B1_BrL_wj chk_B1_BrL_wj
  simp only [hn_B1_BrL_wj, hp_B1_BrL_wj, m_B1_Y, m_B1_dm, m_B1_s, m_B1_t, m_B1_w, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp w 86 23 172 86 10 281 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_bqlo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * (t * Y) - (68 * b2 * dm - 1156 * b2 * vB) * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_bqlo hp_B1_BrL_bqlo chk_B1_BrL_bqlo
  simp only [hn_B1_BrL_bqlo, hp_B1_BrL_bqlo, m_B1_Y, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_s, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_balo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * Y) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * s := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_balo hp_B1_BrL_balo chk_B1_BrL_balo
  simp only [hn_B1_BrL_balo, hp_B1_BrL_balo, m_B1_Y, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_s, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_taillo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Y : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    17 * (4 * (b2 : Int) * (t * Y) - 68 * b2 * s) * vB ≤ (s : Int) * (4 * dmm * (t * Y) - 68 * b2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_taillo hp_B1_BrL_taillo chk_B1_BrL_taillo
  simp only [hn_B1_BrL_taillo, hp_B1_BrL_taillo, m_B1_Y, m_B1_b2, m_B1_dmm, m_B1_s, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_gt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WL : Nat) (b2 : Nat) (dmm : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_WL : 5 * x0 + 3 * u1 + 2 * dt + 10 * e3 + 1 * zp + 10 = WL) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dmm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * (2 * Mt1) * S1) ≤ (sMB : Int) * S1 * WL := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_gt hp_B1_BrL_gt chk_B1_BrL_gt
  simp only [hn_B1_BrL_gt, hp_B1_BrL_gt, m_B1_Mt1, m_B1_WL, m_B1_b2, m_B1_dmm, m_B1_sMB, m_B1_t, m_B1_tmS, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp WL 5 3 2 10 1 10 h_WL, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_glo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (WL : Nat) (Y : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_WL : 5 * x0 + 3 * u1 + 2 * dt + 10 * e3 + 1 * zp + 10 = WL) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * Y) - 68 * b2 * s; let S1 := 4 * (dmm : Int) * (t * Y) - 68 * b2 * s; 4 * (vB : Int) * (6 * (t * Y) * D1 - 2 * (s : Int) * (2 * Mt1) * S1) ≤ (s : Int) * sMB * S1 * WL := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_glo hp_B1_BrL_glo chk_B1_BrL_glo
  simp only [hn_B1_BrL_glo, hp_B1_BrL_glo, m_B1_Mt1, m_B1_WL, m_B1_Y, m_B1_b2, m_B1_dmm, m_B1_s, m_B1_sMB, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp WL 5 3 2 10 1 10 h_WL, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_hqt (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WLdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WLdt * D1 ≤ 48 * sMB * Mt1 * bq := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_hqt hp_B1_BrL_hqt chk_B1_BrL_hqt
  simp only [hn_B1_BrL_hqt, hp_B1_BrL_hqt, m_B1_Mt1, m_B1_UB, m_B1_WLdt, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_sMB, m_B1_t, m_B1_tmS, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_hqlo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WLdt : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * Y) - 68 * b2 * s; let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * (t * Y) - (68 * b2 * dm - 1156 * b2 * vB) * s; 4913 * (UB : Int) * vB * WLdt * D1 ≤ 48 * sMB * Mt1 * bq := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_hqlo hp_B1_BrL_hqlo chk_B1_BrL_hqlo
  simp only [hn_B1_BrL_hqlo, hp_B1_BrL_hqlo, m_B1_Mt1, m_B1_UB, m_B1_WLdt, m_B1_Y, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_s, m_B1_sMB, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_hat (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WLdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (s : Int) * UB * vB * WLdt * D1 ≤ 48 * sMB * Mt1 * ba := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_hat hp_B1_BrL_hat chk_B1_BrL_hat
  simp only [hn_B1_BrL_hat, hp_B1_BrL_hat, m_B1_Mt1, m_B1_UB, m_B1_WLdt, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_s, m_B1_sMB, m_B1_t, m_B1_tmS, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp tmS 24 8 31 24 2 63 h_tmS, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_b2b (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (UB : Nat) (WLdt : Nat) (linL : Nat) (sMB : Nat) (h_UB : 1 * x0 + 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WLdt : 5 * x0 + 3 * u1 + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt) (h_linL : 30 * x0 + 56 * u1 + 200 * dt + 100 * e3 + 10 * zp + 160 = linL) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) :
    289 * (UB : Int) * WLdt ≤ (sMB : Int) * linL := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_b2b hp_B1_BrL_b2b chk_B1_BrL_b2b
  simp only [hn_B1_BrL_b2b, hp_B1_BrL_b2b, m_B1_UB, m_B1_WLdt, m_B1_linL, m_B1_sMB, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp UB 1 1 0 0 0 3 h_UB, ev_m x0 u1 dt e3 zp WLdt 5 3 18 10 1 34 h_WLdt, ev_m x0 u1 dt e3 zp linL 30 56 200 100 10 160 h_linL, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrL_b1alo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (Y : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (linL : Nat) (s : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_Y : 19 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 103 = Y) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_linL : 30 * x0 + 56 * u1 + 200 * dt + 100 * e3 + 10 * zp + 160 = linL) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * Y) - 68 * b2 * s; let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * Y) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * s; 17 * D1 * (s : Int) * vB * linL ≤ 48 * Mt1 * ba := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrL_b1alo hp_B1_BrL_b1alo chk_B1_BrL_b1alo
  simp only [hn_B1_BrL_b1alo, hp_B1_BrL_b1alo, m_B1_Mt1, m_B1_Y, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_linL, m_B1_s, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp Mt1 19 12 55 19 3 86 h_Mt1, ev_m x0 u1 dt e3 zp Y 19 12 55 19 3 103 h_Y, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp linL 30 56 200 100 10 160 h_linL, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrR_D1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (s : Nat) (sMB : Nat) (t : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrR_D1 hp_B1_BrR_D1 chk_B1_BrR_D1
  simp only [hn_B1_BrR_D1, hp_B1_BrR_D1, m_B1_b2, m_B1_s, m_B1_sMB, m_B1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrR_S1 (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) :
    1 ≤ 4 * (dmm : Int) * (t * sMB) - 68 * b2 * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrR_S1 hp_B1_BrR_S1 chk_B1_BrR_S1
  simp only [hn_B1_BrR_S1, hp_B1_BrR_S1, m_B1_b2, m_B1_dmm, m_B1_s, m_B1_sMB, m_B1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrR_wj (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (dm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (w : Nat) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_w : 86 * x0 + 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 281 = w) :
    17 * (w : Int) * (2 * s) ≤ t * sMB * dm := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrR_wj hp_B1_BrR_wj chk_B1_BrR_wj
  simp only [hn_B1_BrR_wj, hp_B1_BrR_wj, m_B1_dm, m_B1_s, m_B1_sMB, m_B1_t, m_B1_w, one5, ev5_c5, ev5_fsc5, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp w 86 23 172 86 10 281 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrR_bqlo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrR_bqlo hp_B1_BrR_bqlo chk_B1_BrR_bqlo
  simp only [hn_B1_BrR_bqlo, hp_B1_BrR_bqlo, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_s, m_B1_sMB, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrR_balo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    1 ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrR_balo hp_B1_BrR_balo chk_B1_BrR_balo
  simp only [hn_B1_BrR_balo, hp_B1_BrR_balo, m_B1_b2, m_B1_dm, m_B1_dmm, m_B1_dp, m_B1_s, m_B1_sMB, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dm 43 3 86 43 5 132 h_dm, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp dp 43 3 86 43 5 149 h_dp, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_BrR_taillo (x0 : Nat) (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_b2 : 43 * x0 + 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * x0 + 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * x0 + 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * x0 + 24 * u1 + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * x0 + 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * x0 + 0 * u1 + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    17 * (4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s)) * vB ≤ (s : Int) * (4 * dmm * (t * sMB) - 68 * b2 * (2 * s)) := by
  have h := le5_sound x0 u1 dt e3 zp hn_B1_BrR_taillo hp_B1_BrR_taillo chk_B1_BrR_taillo
  simp only [hn_B1_BrR_taillo, hp_B1_BrR_taillo, m_B1_b2, m_B1_dmm, m_B1_s, m_B1_sMB, m_B1_t, m_B1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m x0 u1 dt e3 zp b2 43 20 86 43 5 132 h_b2, ev_m x0 u1 dt e3 zp dmm 43 3 86 43 5 115 h_dmm, ev_m x0 u1 dt e3 zp s 36 12 55 19 3 120 h_s, ev_m x0 u1 dt e3 zp sMB 55 24 110 38 6 206 h_sMB, ev_m x0 u1 dt e3 zp t 24 8 31 24 2 80 h_t, ev_m x0 u1 dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C1_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 86
def m_B1_C1_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B1_C1_WR : P5 → P5 := mulLin5 6 11 2 16 1 12
def m_B1_C1_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 36
def m_B1_C1_b2 : P5 → P5 := mulLin5 43 63 86 43 5 132
def m_B1_C1_dm : P5 → P5 := mulLin5 43 46 86 43 5 132
def m_B1_C1_dmm : P5 → P5 := mulLin5 43 46 86 43 5 115
def m_B1_C1_dp : P5 → P5 := mulLin5 43 46 86 43 5 149
def m_B1_C1_s : P5 → P5 := mulLin5 36 48 55 19 3 120
def m_B1_C1_sMB : P5 → P5 := mulLin5 55 79 110 38 6 206
def m_B1_C1_t : P5 → P5 := mulLin5 24 32 31 24 2 80
def m_B1_C1_tmS : P5 → P5 := mulLin5 24 32 31 24 2 63
def m_B1_C1_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B1_C1_gt : P5 := (add5 (add5 (fsc5 68 (m_B1_C1_WR (m_B1_C1_b2 (m_B1_C1_s one5)))) (fsc5 544 (m_B1_C1_b2 (m_B1_C1_sMB (m_B1_C1_vB one5))))) (fsc5 96 (m_B1_C1_b2 (m_B1_C1_t (m_B1_C1_tmS (m_B1_C1_vB one5))))))
def hp_B1_C1_gt : P5 := (add5 (fsc5 4 (m_B1_C1_WR (m_B1_C1_dmm (m_B1_C1_s (m_B1_C1_t one5))))) (fsc5 32 (m_B1_C1_dmm (m_B1_C1_sMB (m_B1_C1_t (m_B1_C1_vB one5))))))
theorem chk_B1_C1_gt : le5 hn_B1_C1_gt hp_B1_C1_gt = true := by rfl
def hn_B1_C1_glo : P5 := (add5 (add5 (fsc5 272 (m_B1_C1_WR (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_s (m_B1_C1_s one5)))))) (fsc5 2176 (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_s (m_B1_C1_sMB (m_B1_C1_vB one5))))))) (fsc5 96 (m_B1_C1_b2 (m_B1_C1_sMB (m_B1_C1_sMB (m_B1_C1_t (m_B1_C1_t (m_B1_C1_vB one5))))))))
def hp_B1_C1_glo : P5 := (add5 (add5 (fsc5 3264 (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_sMB (m_B1_C1_t (m_B1_C1_vB one5)))))) (fsc5 8 (m_B1_C1_WR (m_B1_C1_dmm (m_B1_C1_s (m_B1_C1_s (m_B1_C1_sMB (m_B1_C1_t one5)))))))) (fsc5 64 (m_B1_C1_dmm (m_B1_C1_s (m_B1_C1_sMB (m_B1_C1_sMB (m_B1_C1_t (m_B1_C1_vB one5))))))))
theorem chk_B1_C1_glo : le5 hn_B1_C1_glo hp_B1_C1_glo = true := by rfl
def hn_B1_C1_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dm (m_B1_C1_s one5))))) (fsc5 3264 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_t (m_B1_C1_vB one5))))))) (fsc5 19652 (m_B1_C1_UB (m_B1_C1_WRdt (m_B1_C1_b2 (m_B1_C1_tmS (m_B1_C1_vB one5)))))))
def hp_B1_C1_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_vB one5))))) (fsc5 48 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dp (m_B1_C1_s (m_B1_C1_t one5))))))) (fsc5 48 (m_B1_C1_Mt1 (m_B1_C1_dmm (m_B1_C1_dmm (m_B1_C1_s (m_B1_C1_t one5)))))))
theorem chk_B1_C1_hqt : le5 hn_B1_C1_hqt hp_B1_C1_hqt = true := by rfl
def hn_B1_C1_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dm (m_B1_C1_s (m_B1_C1_s one5)))))) (fsc5 3264 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_sMB (m_B1_C1_t (m_B1_C1_vB one5)))))))) (fsc5 19652 (m_B1_C1_UB (m_B1_C1_WRdt (m_B1_C1_b2 (m_B1_C1_sMB (m_B1_C1_t (m_B1_C1_vB one5))))))))
def hp_B1_C1_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_s (m_B1_C1_vB one5)))))) (fsc5 668168 (m_B1_C1_UB (m_B1_C1_WRdt (m_B1_C1_b2 (m_B1_C1_s (m_B1_C1_vB one5))))))) (add5 (fsc5 48 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dp (m_B1_C1_s (m_B1_C1_sMB (m_B1_C1_t one5))))))) (fsc5 48 (m_B1_C1_Mt1 (m_B1_C1_dmm (m_B1_C1_dmm (m_B1_C1_s (m_B1_C1_sMB (m_B1_C1_t one5)))))))))
theorem chk_B1_C1_hqlo : le5 hn_B1_C1_hqlo hp_B1_C1_hqlo = true := by rfl
def hn_B1_C1_hat : P5 := (add5 (add5 (fsc5 3264 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dm (m_B1_C1_s one5))))) (fsc5 3264 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dm (m_B1_C1_t (m_B1_C1_vB one5))))))) (fsc5 19652 (m_B1_C1_UB (m_B1_C1_WRdt (m_B1_C1_b2 (m_B1_C1_tmS (m_B1_C1_vB one5)))))))
def hp_B1_C1_hat : P5 := (add5 (add5 (fsc5 55488 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dm (m_B1_C1_vB one5))))) (fsc5 48 (m_B1_C1_Mt1 (m_B1_C1_b2 (m_B1_C1_dp (m_B1_C1_s (m_B1_C1_t one5))))))) (fsc5 48 (m_B1_C1_Mt1 (m_B1_C1_dmm (m_B1_C1_dmm (m_B1_C1_s (m_B1_C1_t one5)))))))
theorem chk_B1_C1_hat : le5 hn_B1_C1_hat hp_B1_C1_hat = true := by rfl

theorem cert_B1_C1_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 6 * a + 11 * b + 2 * dt + 16 * e3 + 1 * zp + 12 = WR) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dmm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C1_gt hp_B1_C1_gt chk_B1_C1_gt
  simp only [hn_B1_C1_gt, hp_B1_C1_gt, m_B1_C1_WR, m_B1_C1_b2, m_B1_C1_dmm, m_B1_C1_s, m_B1_C1_sMB, m_B1_C1_t, m_B1_C1_tmS, m_B1_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 6 11 2 16 1 12 h_WR, ev_m a b dt e3 zp b2 43 63 86 43 5 132 h_b2, ev_m a b dt e3 zp dmm 43 46 86 43 5 115 h_dmm, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp sMB 55 79 110 38 6 206 h_sMB, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp tmS 24 32 31 24 2 63 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C1_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 6 * a + 11 * b + 2 * dt + 16 * e3 + 1 * zp + 12 = WR) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dmm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dmm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C1_glo hp_B1_C1_glo chk_B1_C1_glo
  simp only [hn_B1_C1_glo, hp_B1_C1_glo, m_B1_C1_WR, m_B1_C1_b2, m_B1_C1_dmm, m_B1_C1_s, m_B1_C1_sMB, m_B1_C1_t, m_B1_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 6 11 2 16 1 12 h_WR, ev_m a b dt e3 zp b2 43 63 86 43 5 132 h_b2, ev_m a b dt e3 zp dmm 43 46 86 43 5 115 h_dmm, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp sMB 55 79 110 38 6 206 h_sMB, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C1_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C1_hqt hp_B1_C1_hqt chk_B1_C1_hqt
  simp only [hn_B1_C1_hqt, hp_B1_C1_hqt, m_B1_C1_Mt1, m_B1_C1_UB, m_B1_C1_WRdt, m_B1_C1_b2, m_B1_C1_dm, m_B1_C1_dmm, m_B1_C1_dp, m_B1_C1_s, m_B1_C1_t, m_B1_C1_tmS, m_B1_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 19 31 55 19 3 86 h_Mt1, ev_m a b dt e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp WRdt 6 11 18 16 1 36 h_WRdt, ev_m a b dt e3 zp b2 43 63 86 43 5 132 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp dmm 43 46 86 43 5 115 h_dmm, ev_m a b dt e3 zp dp 43 46 86 43 5 149 h_dp, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp tmS 24 32 31 24 2 63 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C1_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 206 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C1_hqlo hp_B1_C1_hqlo chk_B1_C1_hqlo
  simp only [hn_B1_C1_hqlo, hp_B1_C1_hqlo, m_B1_C1_Mt1, m_B1_C1_UB, m_B1_C1_WRdt, m_B1_C1_b2, m_B1_C1_dm, m_B1_C1_dmm, m_B1_C1_dp, m_B1_C1_s, m_B1_C1_sMB, m_B1_C1_t, m_B1_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 19 31 55 19 3 86 h_Mt1, ev_m a b dt e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp WRdt 6 11 18 16 1 36 h_WRdt, ev_m a b dt e3 zp b2 43 63 86 43 5 132 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp dmm 43 46 86 43 5 115 h_dmm, ev_m a b dt e3 zp dp 43 46 86 43 5 149 h_dp, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp sMB 55 79 110 38 6 206 h_sMB, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C1_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 86 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 132 = dm) (h_dmm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 115 = dmm) (h_dp : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 149 = dp) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 120 = s) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 80 = t) (h_tmS : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B1_C1_hat hp_B1_C1_hat chk_B1_C1_hat
  simp only [hn_B1_C1_hat, hp_B1_C1_hat, m_B1_C1_Mt1, m_B1_C1_UB, m_B1_C1_WRdt, m_B1_C1_b2, m_B1_C1_dm, m_B1_C1_dmm, m_B1_C1_dp, m_B1_C1_s, m_B1_C1_t, m_B1_C1_tmS, m_B1_C1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 19 31 55 19 3 86 h_Mt1, ev_m a b dt e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp WRdt 6 11 18 16 1 36 h_WRdt, ev_m a b dt e3 zp b2 43 63 86 43 5 132 h_b2, ev_m a b dt e3 zp dm 43 46 86 43 5 132 h_dm, ev_m a b dt e3 zp dmm 43 46 86 43 5 115 h_dmm, ev_m a b dt e3 zp dp 43 46 86 43 5 149 h_dp, ev_m a b dt e3 zp s 36 48 55 19 3 120 h_s, ev_m a b dt e3 zp t 24 32 31 24 2 80 h_t, ev_m a b dt e3 zp tmS 24 32 31 24 2 63 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C1sh0_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 105
def m_B1_C1sh0_UB : P5 → P5 := mulLin5 1 2 0 0 0 4
def m_B1_C1sh0_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 42
def m_B1_C1sh0_b2 : P5 → P5 := mulLin5 43 63 86 43 5 175
def m_B1_C1sh0_dm : P5 → P5 := mulLin5 43 46 86 43 5 175
def m_B1_C1sh0_dmm : P5 → P5 := mulLin5 43 46 86 43 5 158
def m_B1_C1sh0_dp : P5 → P5 := mulLin5 43 46 86 43 5 192
def m_B1_C1sh0_s : P5 → P5 := mulLin5 36 48 55 19 3 156
def m_B1_C1sh0_sMB : P5 → P5 := mulLin5 55 79 110 38 6 261
def m_B1_C1sh0_t : P5 → P5 := mulLin5 24 32 31 24 2 104
def m_B1_C1sh0_vB : P5 → P5 := mulLin5 1 1 0 0 0 3

def hn_B1_C1sh0_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C1sh0_Mt1 (m_B1_C1sh0_b2 (m_B1_C1sh0_dm (m_B1_C1sh0_s (m_B1_C1sh0_s one5)))))) (fsc5 3264 (m_B1_C1sh0_Mt1 (m_B1_C1sh0_b2 (m_B1_C1sh0_dm (m_B1_C1sh0_sMB (m_B1_C1sh0_t (m_B1_C1sh0_vB one5)))))))) (fsc5 19652 (m_B1_C1sh0_UB (m_B1_C1sh0_WRdt (m_B1_C1sh0_b2 (m_B1_C1sh0_sMB (m_B1_C1sh0_t (m_B1_C1sh0_vB one5))))))))
def hp_B1_C1sh0_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C1sh0_Mt1 (m_B1_C1sh0_b2 (m_B1_C1sh0_dm (m_B1_C1sh0_s (m_B1_C1sh0_vB one5)))))) (fsc5 668168 (m_B1_C1sh0_UB (m_B1_C1sh0_WRdt (m_B1_C1sh0_b2 (m_B1_C1sh0_s (m_B1_C1sh0_vB one5))))))) (add5 (fsc5 48 (m_B1_C1sh0_Mt1 (m_B1_C1sh0_b2 (m_B1_C1sh0_dp (m_B1_C1sh0_s (m_B1_C1sh0_sMB (m_B1_C1sh0_t one5))))))) (fsc5 48 (m_B1_C1sh0_Mt1 (m_B1_C1sh0_dmm (m_B1_C1sh0_dmm (m_B1_C1sh0_s (m_B1_C1sh0_sMB (m_B1_C1sh0_t one5)))))))))
theorem chk_B1_C1sh0_halo : le5 hn_B1_C1sh0_halo hp_B1_C1sh0_halo = true := by rfl

theorem cert_B1_C1sh0_halo (a_s : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a_s + 31 * b + 55 * dt + 19 * e3 + 3 * zp + 105 = Mt1) (h_UB : 1 * a_s + 2 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 6 * a_s + 11 * b + 18 * dt + 16 * e3 + 1 * zp + 42 = WRdt) (h_b2 : 43 * a_s + 63 * b + 86 * dt + 43 * e3 + 5 * zp + 175 = b2) (h_dm : 43 * a_s + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 175 = dm) (h_dmm : 43 * a_s + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 158 = dmm) (h_dp : 43 * a_s + 46 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = dp) (h_s : 36 * a_s + 48 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 55 * a_s + 79 * b + 110 * dt + 38 * e3 + 6 * zp + 261 = sMB) (h_t : 24 * a_s + 32 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a_s + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 3 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a_s b dt e3 zp hn_B1_C1sh0_halo hp_B1_C1sh0_halo chk_B1_C1sh0_halo
  simp only [hn_B1_C1sh0_halo, hp_B1_C1sh0_halo, m_B1_C1sh0_Mt1, m_B1_C1sh0_UB, m_B1_C1sh0_WRdt, m_B1_C1sh0_b2, m_B1_C1sh0_dm, m_B1_C1sh0_dmm, m_B1_C1sh0_dp, m_B1_C1sh0_s, m_B1_C1sh0_sMB, m_B1_C1sh0_t, m_B1_C1sh0_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a_s b dt e3 zp Mt1 19 31 55 19 3 105 h_Mt1, ev_m a_s b dt e3 zp UB 1 2 0 0 0 4 h_UB, ev_m a_s b dt e3 zp WRdt 6 11 18 16 1 42 h_WRdt, ev_m a_s b dt e3 zp b2 43 63 86 43 5 175 h_b2, ev_m a_s b dt e3 zp dm 43 46 86 43 5 175 h_dm, ev_m a_s b dt e3 zp dmm 43 46 86 43 5 158 h_dmm, ev_m a_s b dt e3 zp dp 43 46 86 43 5 192 h_dp, ev_m a_s b dt e3 zp s 36 48 55 19 3 156 h_s, ev_m a_s b dt e3 zp sMB 55 79 110 38 6 261 h_sMB, ev_m a_s b dt e3 zp t 24 32 31 24 2 104 h_t, ev_m a_s b dt e3 zp vB 1 1 0 0 0 3 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C1sh1_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 117
def m_B1_C1sh1_UB : P5 → P5 := mulLin5 1 2 0 0 0 5
def m_B1_C1sh1_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 47
def m_B1_C1sh1_b2 : P5 → P5 := mulLin5 43 63 86 43 5 195
def m_B1_C1sh1_dm : P5 → P5 := mulLin5 43 46 86 43 5 178
def m_B1_C1sh1_dmm : P5 → P5 := mulLin5 43 46 86 43 5 161
def m_B1_C1sh1_dp : P5 → P5 := mulLin5 43 46 86 43 5 195
def m_B1_C1sh1_s : P5 → P5 := mulLin5 36 48 55 19 3 168
def m_B1_C1sh1_sMB : P5 → P5 := mulLin5 55 79 110 38 6 285
def m_B1_C1sh1_t : P5 → P5 := mulLin5 24 32 31 24 2 112
def m_B1_C1sh1_vB : P5 → P5 := mulLin5 1 1 0 0 0 3

def hn_B1_C1sh1_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C1sh1_Mt1 (m_B1_C1sh1_b2 (m_B1_C1sh1_dm (m_B1_C1sh1_s (m_B1_C1sh1_s one5)))))) (fsc5 3264 (m_B1_C1sh1_Mt1 (m_B1_C1sh1_b2 (m_B1_C1sh1_dm (m_B1_C1sh1_sMB (m_B1_C1sh1_t (m_B1_C1sh1_vB one5)))))))) (fsc5 19652 (m_B1_C1sh1_UB (m_B1_C1sh1_WRdt (m_B1_C1sh1_b2 (m_B1_C1sh1_sMB (m_B1_C1sh1_t (m_B1_C1sh1_vB one5))))))))
def hp_B1_C1sh1_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C1sh1_Mt1 (m_B1_C1sh1_b2 (m_B1_C1sh1_dm (m_B1_C1sh1_s (m_B1_C1sh1_vB one5)))))) (fsc5 668168 (m_B1_C1sh1_UB (m_B1_C1sh1_WRdt (m_B1_C1sh1_b2 (m_B1_C1sh1_s (m_B1_C1sh1_vB one5))))))) (add5 (fsc5 48 (m_B1_C1sh1_Mt1 (m_B1_C1sh1_b2 (m_B1_C1sh1_dp (m_B1_C1sh1_s (m_B1_C1sh1_sMB (m_B1_C1sh1_t one5))))))) (fsc5 48 (m_B1_C1sh1_Mt1 (m_B1_C1sh1_dmm (m_B1_C1sh1_dmm (m_B1_C1sh1_s (m_B1_C1sh1_sMB (m_B1_C1sh1_t one5)))))))))
theorem chk_B1_C1sh1_halo : le5 hn_B1_C1sh1_halo hp_B1_C1sh1_halo = true := by rfl

theorem cert_B1_C1sh1_halo (a : Nat) (b_s : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b_s + 55 * dt + 19 * e3 + 3 * zp + 117 = Mt1) (h_UB : 1 * a + 2 * b_s + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 6 * a + 11 * b_s + 18 * dt + 16 * e3 + 1 * zp + 47 = WRdt) (h_b2 : 43 * a + 63 * b_s + 86 * dt + 43 * e3 + 5 * zp + 195 = b2) (h_dm : 43 * a + 46 * b_s + 86 * dt + 43 * e3 + 5 * zp + 178 = dm) (h_dmm : 43 * a + 46 * b_s + 86 * dt + 43 * e3 + 5 * zp + 161 = dmm) (h_dp : 43 * a + 46 * b_s + 86 * dt + 43 * e3 + 5 * zp + 195 = dp) (h_s : 36 * a + 48 * b_s + 55 * dt + 19 * e3 + 3 * zp + 168 = s) (h_sMB : 55 * a + 79 * b_s + 110 * dt + 38 * e3 + 6 * zp + 285 = sMB) (h_t : 24 * a + 32 * b_s + 31 * dt + 24 * e3 + 2 * zp + 112 = t) (h_vB : 1 * a + 1 * b_s + 0 * dt + 0 * e3 + 0 * zp + 3 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b_s dt e3 zp hn_B1_C1sh1_halo hp_B1_C1sh1_halo chk_B1_C1sh1_halo
  simp only [hn_B1_C1sh1_halo, hp_B1_C1sh1_halo, m_B1_C1sh1_Mt1, m_B1_C1sh1_UB, m_B1_C1sh1_WRdt, m_B1_C1sh1_b2, m_B1_C1sh1_dm, m_B1_C1sh1_dmm, m_B1_C1sh1_dp, m_B1_C1sh1_s, m_B1_C1sh1_sMB, m_B1_C1sh1_t, m_B1_C1sh1_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b_s dt e3 zp Mt1 19 31 55 19 3 117 h_Mt1, ev_m a b_s dt e3 zp UB 1 2 0 0 0 5 h_UB, ev_m a b_s dt e3 zp WRdt 6 11 18 16 1 47 h_WRdt, ev_m a b_s dt e3 zp b2 43 63 86 43 5 195 h_b2, ev_m a b_s dt e3 zp dm 43 46 86 43 5 178 h_dm, ev_m a b_s dt e3 zp dmm 43 46 86 43 5 161 h_dmm, ev_m a b_s dt e3 zp dp 43 46 86 43 5 195 h_dp, ev_m a b_s dt e3 zp s 36 48 55 19 3 168 h_s, ev_m a b_s dt e3 zp sMB 55 79 110 38 6 285 h_sMB, ev_m a b_s dt e3 zp t 24 32 31 24 2 112 h_t, ev_m a b_s dt e3 zp vB 1 1 0 0 0 3 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C1sh2_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 141
def m_B1_C1sh2_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B1_C1sh2_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 54
def m_B1_C1sh2_b2 : P5 → P5 := mulLin5 43 63 86 43 5 218
def m_B1_C1sh2_dm : P5 → P5 := mulLin5 43 46 86 43 5 218
def m_B1_C1sh2_dmm : P5 → P5 := mulLin5 43 46 86 43 5 201
def m_B1_C1sh2_dp : P5 → P5 := mulLin5 43 46 86 43 5 235
def m_B1_C1sh2_s : P5 → P5 := mulLin5 36 48 55 19 3 175
def m_B1_C1sh2_sMB : P5 → P5 := mulLin5 55 79 110 38 6 316
def m_B1_C1sh2_t : P5 → P5 := mulLin5 24 32 31 24 2 111
def m_B1_C1sh2_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B1_C1sh2_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C1sh2_Mt1 (m_B1_C1sh2_b2 (m_B1_C1sh2_dm (m_B1_C1sh2_s (m_B1_C1sh2_s one5)))))) (fsc5 3264 (m_B1_C1sh2_Mt1 (m_B1_C1sh2_b2 (m_B1_C1sh2_dm (m_B1_C1sh2_sMB (m_B1_C1sh2_t (m_B1_C1sh2_vB one5)))))))) (fsc5 19652 (m_B1_C1sh2_UB (m_B1_C1sh2_WRdt (m_B1_C1sh2_b2 (m_B1_C1sh2_sMB (m_B1_C1sh2_t (m_B1_C1sh2_vB one5))))))))
def hp_B1_C1sh2_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C1sh2_Mt1 (m_B1_C1sh2_b2 (m_B1_C1sh2_dm (m_B1_C1sh2_s (m_B1_C1sh2_vB one5)))))) (fsc5 668168 (m_B1_C1sh2_UB (m_B1_C1sh2_WRdt (m_B1_C1sh2_b2 (m_B1_C1sh2_s (m_B1_C1sh2_vB one5))))))) (add5 (fsc5 48 (m_B1_C1sh2_Mt1 (m_B1_C1sh2_b2 (m_B1_C1sh2_dp (m_B1_C1sh2_s (m_B1_C1sh2_sMB (m_B1_C1sh2_t one5))))))) (fsc5 48 (m_B1_C1sh2_Mt1 (m_B1_C1sh2_dmm (m_B1_C1sh2_dmm (m_B1_C1sh2_s (m_B1_C1sh2_sMB (m_B1_C1sh2_t one5)))))))))
theorem chk_B1_C1sh2_halo : le5 hn_B1_C1sh2_halo hp_B1_C1sh2_halo = true := by rfl

theorem cert_B1_C1sh2_halo (a : Nat) (b : Nat) (dt_s : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt_s + 19 * e3 + 3 * zp + 141 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt_s + 0 * e3 + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt_s + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt_s + 43 * e3 + 5 * zp + 218 = b2) (h_dm : 43 * a + 46 * b + 86 * dt_s + 43 * e3 + 5 * zp + 218 = dm) (h_dmm : 43 * a + 46 * b + 86 * dt_s + 43 * e3 + 5 * zp + 201 = dmm) (h_dp : 43 * a + 46 * b + 86 * dt_s + 43 * e3 + 5 * zp + 235 = dp) (h_s : 36 * a + 48 * b + 55 * dt_s + 19 * e3 + 3 * zp + 175 = s) (h_sMB : 55 * a + 79 * b + 110 * dt_s + 38 * e3 + 6 * zp + 316 = sMB) (h_t : 24 * a + 32 * b + 31 * dt_s + 24 * e3 + 2 * zp + 111 = t) (h_vB : 1 * a + 1 * b + 0 * dt_s + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt_s e3 zp hn_B1_C1sh2_halo hp_B1_C1sh2_halo chk_B1_C1sh2_halo
  simp only [hn_B1_C1sh2_halo, hp_B1_C1sh2_halo, m_B1_C1sh2_Mt1, m_B1_C1sh2_UB, m_B1_C1sh2_WRdt, m_B1_C1sh2_b2, m_B1_C1sh2_dm, m_B1_C1sh2_dmm, m_B1_C1sh2_dp, m_B1_C1sh2_s, m_B1_C1sh2_sMB, m_B1_C1sh2_t, m_B1_C1sh2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt_s e3 zp Mt1 19 31 55 19 3 141 h_Mt1, ev_m a b dt_s e3 zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt_s e3 zp WRdt 6 11 18 16 1 54 h_WRdt, ev_m a b dt_s e3 zp b2 43 63 86 43 5 218 h_b2, ev_m a b dt_s e3 zp dm 43 46 86 43 5 218 h_dm, ev_m a b dt_s e3 zp dmm 43 46 86 43 5 201 h_dmm, ev_m a b dt_s e3 zp dp 43 46 86 43 5 235 h_dp, ev_m a b dt_s e3 zp s 36 48 55 19 3 175 h_s, ev_m a b dt_s e3 zp sMB 55 79 110 38 6 316 h_sMB, ev_m a b dt_s e3 zp t 24 32 31 24 2 111 h_t, ev_m a b dt_s e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C1sh3_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 105
def m_B1_C1sh3_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B1_C1sh3_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 52
def m_B1_C1sh3_b2 : P5 → P5 := mulLin5 43 63 86 43 5 175
def m_B1_C1sh3_dm : P5 → P5 := mulLin5 43 46 86 43 5 175
def m_B1_C1sh3_dmm : P5 → P5 := mulLin5 43 46 86 43 5 158
def m_B1_C1sh3_dp : P5 → P5 := mulLin5 43 46 86 43 5 192
def m_B1_C1sh3_s : P5 → P5 := mulLin5 36 48 55 19 3 139
def m_B1_C1sh3_sMB : P5 → P5 := mulLin5 55 79 110 38 6 244
def m_B1_C1sh3_t : P5 → P5 := mulLin5 24 32 31 24 2 104
def m_B1_C1sh3_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B1_C1sh3_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C1sh3_Mt1 (m_B1_C1sh3_b2 (m_B1_C1sh3_dm (m_B1_C1sh3_s (m_B1_C1sh3_s one5)))))) (fsc5 3264 (m_B1_C1sh3_Mt1 (m_B1_C1sh3_b2 (m_B1_C1sh3_dm (m_B1_C1sh3_sMB (m_B1_C1sh3_t (m_B1_C1sh3_vB one5)))))))) (fsc5 19652 (m_B1_C1sh3_UB (m_B1_C1sh3_WRdt (m_B1_C1sh3_b2 (m_B1_C1sh3_sMB (m_B1_C1sh3_t (m_B1_C1sh3_vB one5))))))))
def hp_B1_C1sh3_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C1sh3_Mt1 (m_B1_C1sh3_b2 (m_B1_C1sh3_dm (m_B1_C1sh3_s (m_B1_C1sh3_vB one5)))))) (fsc5 668168 (m_B1_C1sh3_UB (m_B1_C1sh3_WRdt (m_B1_C1sh3_b2 (m_B1_C1sh3_s (m_B1_C1sh3_vB one5))))))) (add5 (fsc5 48 (m_B1_C1sh3_Mt1 (m_B1_C1sh3_b2 (m_B1_C1sh3_dp (m_B1_C1sh3_s (m_B1_C1sh3_sMB (m_B1_C1sh3_t one5))))))) (fsc5 48 (m_B1_C1sh3_Mt1 (m_B1_C1sh3_dmm (m_B1_C1sh3_dmm (m_B1_C1sh3_s (m_B1_C1sh3_sMB (m_B1_C1sh3_t one5)))))))))
theorem chk_B1_C1sh3_halo : le5 hn_B1_C1sh3_halo hp_B1_C1sh3_halo = true := by rfl

theorem cert_B1_C1sh3_halo (a : Nat) (b : Nat) (dt : Nat) (e3_s : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3_s + 3 * zp + 105 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3_s + 0 * zp + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3_s + 1 * zp + 52 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3_s + 5 * zp + 175 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3_s + 5 * zp + 175 = dm) (h_dmm : 43 * a + 46 * b + 86 * dt + 43 * e3_s + 5 * zp + 158 = dmm) (h_dp : 43 * a + 46 * b + 86 * dt + 43 * e3_s + 5 * zp + 192 = dp) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3_s + 3 * zp + 139 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3_s + 6 * zp + 244 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3_s + 2 * zp + 104 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3_s + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3_s zp hn_B1_C1sh3_halo hp_B1_C1sh3_halo chk_B1_C1sh3_halo
  simp only [hn_B1_C1sh3_halo, hp_B1_C1sh3_halo, m_B1_C1sh3_Mt1, m_B1_C1sh3_UB, m_B1_C1sh3_WRdt, m_B1_C1sh3_b2, m_B1_C1sh3_dm, m_B1_C1sh3_dmm, m_B1_C1sh3_dp, m_B1_C1sh3_s, m_B1_C1sh3_sMB, m_B1_C1sh3_t, m_B1_C1sh3_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3_s zp Mt1 19 31 55 19 3 105 h_Mt1, ev_m a b dt e3_s zp UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3_s zp WRdt 6 11 18 16 1 52 h_WRdt, ev_m a b dt e3_s zp b2 43 63 86 43 5 175 h_b2, ev_m a b dt e3_s zp dm 43 46 86 43 5 175 h_dm, ev_m a b dt e3_s zp dmm 43 46 86 43 5 158 h_dmm, ev_m a b dt e3_s zp dp 43 46 86 43 5 192 h_dp, ev_m a b dt e3_s zp s 36 48 55 19 3 139 h_s, ev_m a b dt e3_s zp sMB 55 79 110 38 6 244 h_sMB, ev_m a b dt e3_s zp t 24 32 31 24 2 104 h_t, ev_m a b dt e3_s zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C1sh4_Mt1 : P5 → P5 := mulLin5 19 31 55 19 3 89
def m_B1_C1sh4_UB : P5 → P5 := mulLin5 1 2 0 0 0 3
def m_B1_C1sh4_WRdt : P5 → P5 := mulLin5 6 11 18 16 1 37
def m_B1_C1sh4_b2 : P5 → P5 := mulLin5 43 63 86 43 5 137
def m_B1_C1sh4_dm : P5 → P5 := mulLin5 43 46 86 43 5 137
def m_B1_C1sh4_dmm : P5 → P5 := mulLin5 43 46 86 43 5 120
def m_B1_C1sh4_dp : P5 → P5 := mulLin5 43 46 86 43 5 154
def m_B1_C1sh4_s : P5 → P5 := mulLin5 36 48 55 19 3 123
def m_B1_C1sh4_sMB : P5 → P5 := mulLin5 55 79 110 38 6 212
def m_B1_C1sh4_t : P5 → P5 := mulLin5 24 32 31 24 2 82
def m_B1_C1sh4_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B1_C1sh4_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C1sh4_Mt1 (m_B1_C1sh4_b2 (m_B1_C1sh4_dm (m_B1_C1sh4_s (m_B1_C1sh4_s one5)))))) (fsc5 3264 (m_B1_C1sh4_Mt1 (m_B1_C1sh4_b2 (m_B1_C1sh4_dm (m_B1_C1sh4_sMB (m_B1_C1sh4_t (m_B1_C1sh4_vB one5)))))))) (fsc5 19652 (m_B1_C1sh4_UB (m_B1_C1sh4_WRdt (m_B1_C1sh4_b2 (m_B1_C1sh4_sMB (m_B1_C1sh4_t (m_B1_C1sh4_vB one5))))))))
def hp_B1_C1sh4_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C1sh4_Mt1 (m_B1_C1sh4_b2 (m_B1_C1sh4_dm (m_B1_C1sh4_s (m_B1_C1sh4_vB one5)))))) (fsc5 668168 (m_B1_C1sh4_UB (m_B1_C1sh4_WRdt (m_B1_C1sh4_b2 (m_B1_C1sh4_s (m_B1_C1sh4_vB one5))))))) (add5 (fsc5 48 (m_B1_C1sh4_Mt1 (m_B1_C1sh4_b2 (m_B1_C1sh4_dp (m_B1_C1sh4_s (m_B1_C1sh4_sMB (m_B1_C1sh4_t one5))))))) (fsc5 48 (m_B1_C1sh4_Mt1 (m_B1_C1sh4_dmm (m_B1_C1sh4_dmm (m_B1_C1sh4_s (m_B1_C1sh4_sMB (m_B1_C1sh4_t one5)))))))))
theorem chk_B1_C1sh4_halo : le5 hn_B1_C1sh4_halo hp_B1_C1sh4_halo = true := by rfl

theorem cert_B1_C1sh4_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp_s : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 19 * a + 31 * b + 55 * dt + 19 * e3 + 3 * zp_s + 89 = Mt1) (h_UB : 1 * a + 2 * b + 0 * dt + 0 * e3 + 0 * zp_s + 3 = UB) (h_WRdt : 6 * a + 11 * b + 18 * dt + 16 * e3 + 1 * zp_s + 37 = WRdt) (h_b2 : 43 * a + 63 * b + 86 * dt + 43 * e3 + 5 * zp_s + 137 = b2) (h_dm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp_s + 137 = dm) (h_dmm : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp_s + 120 = dmm) (h_dp : 43 * a + 46 * b + 86 * dt + 43 * e3 + 5 * zp_s + 154 = dp) (h_s : 36 * a + 48 * b + 55 * dt + 19 * e3 + 3 * zp_s + 123 = s) (h_sMB : 55 * a + 79 * b + 110 * dt + 38 * e3 + 6 * zp_s + 212 = sMB) (h_t : 24 * a + 32 * b + 31 * dt + 24 * e3 + 2 * zp_s + 82 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp_s + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp_s hn_B1_C1sh4_halo hp_B1_C1sh4_halo chk_B1_C1sh4_halo
  simp only [hn_B1_C1sh4_halo, hp_B1_C1sh4_halo, m_B1_C1sh4_Mt1, m_B1_C1sh4_UB, m_B1_C1sh4_WRdt, m_B1_C1sh4_b2, m_B1_C1sh4_dm, m_B1_C1sh4_dmm, m_B1_C1sh4_dp, m_B1_C1sh4_s, m_B1_C1sh4_sMB, m_B1_C1sh4_t, m_B1_C1sh4_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp_s Mt1 19 31 55 19 3 89 h_Mt1, ev_m a b dt e3 zp_s UB 1 2 0 0 0 3 h_UB, ev_m a b dt e3 zp_s WRdt 6 11 18 16 1 37 h_WRdt, ev_m a b dt e3 zp_s b2 43 63 86 43 5 137 h_b2, ev_m a b dt e3 zp_s dm 43 46 86 43 5 137 h_dm, ev_m a b dt e3 zp_s dmm 43 46 86 43 5 120 h_dmm, ev_m a b dt e3 zp_s dp 43 46 86 43 5 154 h_dp, ev_m a b dt e3 zp_s s 36 48 55 19 3 123 h_s, ev_m a b dt e3 zp_s sMB 55 79 110 38 6 212 h_sMB, ev_m a b dt e3 zp_s t 24 32 31 24 2 82 h_t, ev_m a b dt e3 zp_s vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C2_Mt1 : P5 → P5 := mulLin5 31 43 55 19 3 98
def m_B1_C2_UB : P5 → P5 := mulLin5 2 3 0 0 0 4
def m_B1_C2_WR : P5 → P5 := mulLin5 12 18 2 16 1 30
def m_B1_C2_WRdt : P5 → P5 := mulLin5 12 18 18 16 1 54
def m_B1_C2_b2 : P5 → P5 := mulLin5 63 83 86 43 5 152
def m_B1_C2_dm : P5 → P5 := mulLin5 46 49 86 43 5 135
def m_B1_C2_dmm : P5 → P5 := mulLin5 46 49 86 43 5 118
def m_B1_C2_dp : P5 → P5 := mulLin5 46 49 86 43 5 152
def m_B1_C2_s : P5 → P5 := mulLin5 48 60 55 19 3 132
def m_B1_C2_sMB : P5 → P5 := mulLin5 79 103 110 38 6 230
def m_B1_C2_t : P5 → P5 := mulLin5 32 40 31 24 2 88
def m_B1_C2_tmS : P5 → P5 := mulLin5 32 40 31 24 2 71
def m_B1_C2_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B1_C2_gt : P5 := (add5 (add5 (fsc5 68 (m_B1_C2_WR (m_B1_C2_b2 (m_B1_C2_s one5)))) (fsc5 544 (m_B1_C2_b2 (m_B1_C2_sMB (m_B1_C2_vB one5))))) (fsc5 96 (m_B1_C2_b2 (m_B1_C2_t (m_B1_C2_tmS (m_B1_C2_vB one5))))))
def hp_B1_C2_gt : P5 := (add5 (fsc5 4 (m_B1_C2_WR (m_B1_C2_dmm (m_B1_C2_s (m_B1_C2_t one5))))) (fsc5 32 (m_B1_C2_dmm (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_vB one5))))))
theorem chk_B1_C2_gt : le5 hn_B1_C2_gt hp_B1_C2_gt = true := by rfl
def hn_B1_C2_glo : P5 := (add5 (add5 (fsc5 272 (m_B1_C2_WR (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_s (m_B1_C2_s one5)))))) (fsc5 2176 (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_vB one5))))))) (fsc5 96 (m_B1_C2_b2 (m_B1_C2_sMB (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_t (m_B1_C2_vB one5))))))))
def hp_B1_C2_glo : P5 := (add5 (add5 (fsc5 3264 (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_vB one5)))))) (fsc5 8 (m_B1_C2_WR (m_B1_C2_dmm (m_B1_C2_s (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_t one5)))))))) (fsc5 64 (m_B1_C2_dmm (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_vB one5))))))))
theorem chk_B1_C2_glo : le5 hn_B1_C2_glo hp_B1_C2_glo = true := by rfl
def hn_B1_C2_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_s one5))))) (fsc5 3264 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_t (m_B1_C2_vB one5))))))) (fsc5 19652 (m_B1_C2_UB (m_B1_C2_WRdt (m_B1_C2_b2 (m_B1_C2_tmS (m_B1_C2_vB one5)))))))
def hp_B1_C2_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_vB one5))))) (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dp (m_B1_C2_s (m_B1_C2_t one5))))))) (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_dmm (m_B1_C2_dmm (m_B1_C2_s (m_B1_C2_t one5)))))))
theorem chk_B1_C2_hqt : le5 hn_B1_C2_hqt hp_B1_C2_hqt = true := by rfl
def hn_B1_C2_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_s (m_B1_C2_s one5)))))) (fsc5 3264 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_vB one5)))))))) (fsc5 19652 (m_B1_C2_UB (m_B1_C2_WRdt (m_B1_C2_b2 (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_vB one5))))))))
def hp_B1_C2_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_s (m_B1_C2_vB one5)))))) (fsc5 668168 (m_B1_C2_UB (m_B1_C2_WRdt (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_vB one5))))))) (add5 (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dp (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_t one5))))))) (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_dmm (m_B1_C2_dmm (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_t one5)))))))))
theorem chk_B1_C2_hqlo : le5 hn_B1_C2_hqlo hp_B1_C2_hqlo = true := by rfl
def hn_B1_C2_hat : P5 := (add5 (add5 (fsc5 3264 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_s one5))))) (fsc5 3264 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_t (m_B1_C2_vB one5))))))) (fsc5 19652 (m_B1_C2_UB (m_B1_C2_WRdt (m_B1_C2_b2 (m_B1_C2_tmS (m_B1_C2_vB one5)))))))
def hp_B1_C2_hat : P5 := (add5 (add5 (fsc5 55488 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_vB one5))))) (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dp (m_B1_C2_s (m_B1_C2_t one5))))))) (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_dmm (m_B1_C2_dmm (m_B1_C2_s (m_B1_C2_t one5)))))))
theorem chk_B1_C2_hat : le5 hn_B1_C2_hat hp_B1_C2_hat = true := by rfl
def hn_B1_C2_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_s (m_B1_C2_s one5)))))) (fsc5 3264 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_vB one5)))))))) (fsc5 19652 (m_B1_C2_UB (m_B1_C2_WRdt (m_B1_C2_b2 (m_B1_C2_sMB (m_B1_C2_t (m_B1_C2_vB one5))))))))
def hp_B1_C2_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dm (m_B1_C2_s (m_B1_C2_vB one5)))))) (fsc5 668168 (m_B1_C2_UB (m_B1_C2_WRdt (m_B1_C2_b2 (m_B1_C2_s (m_B1_C2_vB one5))))))) (add5 (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_b2 (m_B1_C2_dp (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_t one5))))))) (fsc5 48 (m_B1_C2_Mt1 (m_B1_C2_dmm (m_B1_C2_dmm (m_B1_C2_s (m_B1_C2_sMB (m_B1_C2_t one5)))))))))
theorem chk_B1_C2_halo : le5 hn_B1_C2_halo hp_B1_C2_halo = true := by rfl

theorem cert_B1_C2_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 12 * a + 18 * b + 2 * dt + 16 * e3 + 1 * zp + 30 = WR) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = b2) (h_dmm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 118 = dmm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_tmS : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dmm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C2_gt hp_B1_C2_gt chk_B1_C2_gt
  simp only [hn_B1_C2_gt, hp_B1_C2_gt, m_B1_C2_WR, m_B1_C2_b2, m_B1_C2_dmm, m_B1_C2_s, m_B1_C2_sMB, m_B1_C2_t, m_B1_C2_tmS, m_B1_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 12 18 2 16 1 30 h_WR, ev_m a b dt e3 zp b2 63 83 86 43 5 152 h_b2, ev_m a b dt e3 zp dmm 46 49 86 43 5 118 h_dmm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp tmS 32 40 31 24 2 71 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C2_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 12 * a + 18 * b + 2 * dt + 16 * e3 + 1 * zp + 30 = WR) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = b2) (h_dmm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 118 = dmm) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dmm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C2_glo hp_B1_C2_glo chk_B1_C2_glo
  simp only [hn_B1_C2_glo, hp_B1_C2_glo, m_B1_C2_WR, m_B1_C2_b2, m_B1_C2_dmm, m_B1_C2_s, m_B1_C2_sMB, m_B1_C2_t, m_B1_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 12 18 2 16 1 30 h_WR, ev_m a b dt e3 zp b2 63 83 86 43 5 152 h_b2, ev_m a b dt e3 zp dmm 46 49 86 43 5 118 h_dmm, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C2_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_dmm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 118 = dmm) (h_dp : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = dp) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_tmS : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C2_hqt hp_B1_C2_hqt chk_B1_C2_hqt
  simp only [hn_B1_C2_hqt, hp_B1_C2_hqt, m_B1_C2_Mt1, m_B1_C2_UB, m_B1_C2_WRdt, m_B1_C2_b2, m_B1_C2_dm, m_B1_C2_dmm, m_B1_C2_dp, m_B1_C2_s, m_B1_C2_t, m_B1_C2_tmS, m_B1_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 152 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp dmm 46 49 86 43 5 118 h_dmm, ev_m a b dt e3 zp dp 46 49 86 43 5 152 h_dp, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp tmS 32 40 31 24 2 71 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C2_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_dmm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 118 = dmm) (h_dp : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = dp) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C2_hqlo hp_B1_C2_hqlo chk_B1_C2_hqlo
  simp only [hn_B1_C2_hqlo, hp_B1_C2_hqlo, m_B1_C2_Mt1, m_B1_C2_UB, m_B1_C2_WRdt, m_B1_C2_b2, m_B1_C2_dm, m_B1_C2_dmm, m_B1_C2_dp, m_B1_C2_s, m_B1_C2_sMB, m_B1_C2_t, m_B1_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 152 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp dmm 46 49 86 43 5 118 h_dmm, ev_m a b dt e3 zp dp 46 49 86 43 5 152 h_dp, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C2_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_dmm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 118 = dmm) (h_dp : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = dp) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_tmS : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B1_C2_hat hp_B1_C2_hat chk_B1_C2_hat
  simp only [hn_B1_C2_hat, hp_B1_C2_hat, m_B1_C2_Mt1, m_B1_C2_UB, m_B1_C2_WRdt, m_B1_C2_b2, m_B1_C2_dm, m_B1_C2_dmm, m_B1_C2_dp, m_B1_C2_s, m_B1_C2_t, m_B1_C2_tmS, m_B1_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 152 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp dmm 46 49 86 43 5 118 h_dmm, ev_m a b dt e3 zp dp 46 49 86 43 5 152 h_dp, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp tmS 32 40 31 24 2 71 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C2_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 31 * a + 43 * b + 55 * dt + 19 * e3 + 3 * zp + 98 = Mt1) (h_UB : 2 * a + 3 * b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB) (h_WRdt : 12 * a + 18 * b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt) (h_b2 : 63 * a + 83 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = b2) (h_dm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 135 = dm) (h_dmm : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 118 = dmm) (h_dp : 46 * a + 49 * b + 86 * dt + 43 * e3 + 5 * zp + 152 = dp) (h_s : 48 * a + 60 * b + 55 * dt + 19 * e3 + 3 * zp + 132 = s) (h_sMB : 79 * a + 103 * b + 110 * dt + 38 * e3 + 6 * zp + 230 = sMB) (h_t : 32 * a + 40 * b + 31 * dt + 24 * e3 + 2 * zp + 88 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B1_C2_halo hp_B1_C2_halo chk_B1_C2_halo
  simp only [hn_B1_C2_halo, hp_B1_C2_halo, m_B1_C2_Mt1, m_B1_C2_UB, m_B1_C2_WRdt, m_B1_C2_b2, m_B1_C2_dm, m_B1_C2_dmm, m_B1_C2_dp, m_B1_C2_s, m_B1_C2_sMB, m_B1_C2_t, m_B1_C2_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 31 43 55 19 3 98 h_Mt1, ev_m a b dt e3 zp UB 2 3 0 0 0 4 h_UB, ev_m a b dt e3 zp WRdt 12 18 18 16 1 54 h_WRdt, ev_m a b dt e3 zp b2 63 83 86 43 5 152 h_b2, ev_m a b dt e3 zp dm 46 49 86 43 5 135 h_dm, ev_m a b dt e3 zp dmm 46 49 86 43 5 118 h_dmm, ev_m a b dt e3 zp dp 46 49 86 43 5 152 h_dp, ev_m a b dt e3 zp s 48 60 55 19 3 132 h_s, ev_m a b dt e3 zp sMB 79 103 110 38 6 230 h_sMB, ev_m a b dt e3 zp t 32 40 31 24 2 88 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C3a_Mt1 : P5 → P5 := mulLin5 43 55 55 19 3 110
def m_B1_C3a_UB : P5 → P5 := mulLin5 3 4 0 0 0 5
def m_B1_C3a_WR : P5 → P5 := mulLin5 19 23 2 16 1 50
def m_B1_C3a_WRdt : P5 → P5 := mulLin5 19 23 18 16 1 74
def m_B1_C3a_b2 : P5 → P5 := mulLin5 83 103 86 43 5 172
def m_B1_C3a_dm : P5 → P5 := mulLin5 49 52 86 43 5 138
def m_B1_C3a_dmm : P5 → P5 := mulLin5 49 52 86 43 5 121
def m_B1_C3a_dp : P5 → P5 := mulLin5 49 52 86 43 5 155
def m_B1_C3a_s : P5 → P5 := mulLin5 60 72 55 19 3 144
def m_B1_C3a_sMB : P5 → P5 := mulLin5 103 127 110 38 6 254
def m_B1_C3a_t : P5 → P5 := mulLin5 40 48 31 24 2 96
def m_B1_C3a_tmS : P5 → P5 := mulLin5 40 48 31 24 2 79
def m_B1_C3a_vB : P5 → P5 := mulLin5 1 1 0 0 0 2

def hn_B1_C3a_gt : P5 := (add5 (add5 (fsc5 68 (m_B1_C3a_WR (m_B1_C3a_b2 (m_B1_C3a_s one5)))) (fsc5 544 (m_B1_C3a_b2 (m_B1_C3a_sMB (m_B1_C3a_vB one5))))) (fsc5 96 (m_B1_C3a_b2 (m_B1_C3a_t (m_B1_C3a_tmS (m_B1_C3a_vB one5))))))
def hp_B1_C3a_gt : P5 := (add5 (fsc5 4 (m_B1_C3a_WR (m_B1_C3a_dmm (m_B1_C3a_s (m_B1_C3a_t one5))))) (fsc5 32 (m_B1_C3a_dmm (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_vB one5))))))
theorem chk_B1_C3a_gt : le5 hn_B1_C3a_gt hp_B1_C3a_gt = true := by rfl
def hn_B1_C3a_glo : P5 := (add5 (add5 (fsc5 272 (m_B1_C3a_WR (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_s (m_B1_C3a_s one5)))))) (fsc5 2176 (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_vB one5))))))) (fsc5 96 (m_B1_C3a_b2 (m_B1_C3a_sMB (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_t (m_B1_C3a_vB one5))))))))
def hp_B1_C3a_glo : P5 := (add5 (add5 (fsc5 3264 (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_vB one5)))))) (fsc5 8 (m_B1_C3a_WR (m_B1_C3a_dmm (m_B1_C3a_s (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_t one5)))))))) (fsc5 64 (m_B1_C3a_dmm (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_vB one5))))))))
theorem chk_B1_C3a_glo : le5 hn_B1_C3a_glo hp_B1_C3a_glo = true := by rfl
def hn_B1_C3a_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_s one5))))) (fsc5 3264 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_t (m_B1_C3a_vB one5))))))) (fsc5 19652 (m_B1_C3a_UB (m_B1_C3a_WRdt (m_B1_C3a_b2 (m_B1_C3a_tmS (m_B1_C3a_vB one5)))))))
def hp_B1_C3a_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_vB one5))))) (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dp (m_B1_C3a_s (m_B1_C3a_t one5))))))) (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_dmm (m_B1_C3a_dmm (m_B1_C3a_s (m_B1_C3a_t one5)))))))
theorem chk_B1_C3a_hqt : le5 hn_B1_C3a_hqt hp_B1_C3a_hqt = true := by rfl
def hn_B1_C3a_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_s (m_B1_C3a_s one5)))))) (fsc5 3264 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_vB one5)))))))) (fsc5 19652 (m_B1_C3a_UB (m_B1_C3a_WRdt (m_B1_C3a_b2 (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_vB one5))))))))
def hp_B1_C3a_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_s (m_B1_C3a_vB one5)))))) (fsc5 668168 (m_B1_C3a_UB (m_B1_C3a_WRdt (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_vB one5))))))) (add5 (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dp (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_t one5))))))) (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_dmm (m_B1_C3a_dmm (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_t one5)))))))))
theorem chk_B1_C3a_hqlo : le5 hn_B1_C3a_hqlo hp_B1_C3a_hqlo = true := by rfl
def hn_B1_C3a_hat : P5 := (add5 (add5 (fsc5 3264 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_s one5))))) (fsc5 3264 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_t (m_B1_C3a_vB one5))))))) (fsc5 19652 (m_B1_C3a_UB (m_B1_C3a_WRdt (m_B1_C3a_b2 (m_B1_C3a_tmS (m_B1_C3a_vB one5)))))))
def hp_B1_C3a_hat : P5 := (add5 (add5 (fsc5 55488 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_vB one5))))) (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dp (m_B1_C3a_s (m_B1_C3a_t one5))))))) (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_dmm (m_B1_C3a_dmm (m_B1_C3a_s (m_B1_C3a_t one5)))))))
theorem chk_B1_C3a_hat : le5 hn_B1_C3a_hat hp_B1_C3a_hat = true := by rfl
def hn_B1_C3a_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_s (m_B1_C3a_s one5)))))) (fsc5 3264 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_vB one5)))))))) (fsc5 19652 (m_B1_C3a_UB (m_B1_C3a_WRdt (m_B1_C3a_b2 (m_B1_C3a_sMB (m_B1_C3a_t (m_B1_C3a_vB one5))))))))
def hp_B1_C3a_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dm (m_B1_C3a_s (m_B1_C3a_vB one5)))))) (fsc5 668168 (m_B1_C3a_UB (m_B1_C3a_WRdt (m_B1_C3a_b2 (m_B1_C3a_s (m_B1_C3a_vB one5))))))) (add5 (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_b2 (m_B1_C3a_dp (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_t one5))))))) (fsc5 48 (m_B1_C3a_Mt1 (m_B1_C3a_dmm (m_B1_C3a_dmm (m_B1_C3a_s (m_B1_C3a_sMB (m_B1_C3a_t one5)))))))))
theorem chk_B1_C3a_halo : le5 hn_B1_C3a_halo hp_B1_C3a_halo = true := by rfl

theorem cert_B1_C3a_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 19 * a + 23 * b + 2 * dt + 16 * e3 + 1 * zp + 50 = WR) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 172 = b2) (h_dmm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 121 = dmm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_tmS : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dmm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C3a_gt hp_B1_C3a_gt chk_B1_C3a_gt
  simp only [hn_B1_C3a_gt, hp_B1_C3a_gt, m_B1_C3a_WR, m_B1_C3a_b2, m_B1_C3a_dmm, m_B1_C3a_s, m_B1_C3a_sMB, m_B1_C3a_t, m_B1_C3a_tmS, m_B1_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 19 23 2 16 1 50 h_WR, ev_m a b dt e3 zp b2 83 103 86 43 5 172 h_b2, ev_m a b dt e3 zp dmm 49 52 86 43 5 121 h_dmm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp tmS 40 48 31 24 2 79 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3a_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 19 * a + 23 * b + 2 * dt + 16 * e3 + 1 * zp + 50 = WR) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 172 = b2) (h_dmm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 121 = dmm) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dmm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C3a_glo hp_B1_C3a_glo chk_B1_C3a_glo
  simp only [hn_B1_C3a_glo, hp_B1_C3a_glo, m_B1_C3a_WR, m_B1_C3a_b2, m_B1_C3a_dmm, m_B1_C3a_s, m_B1_C3a_sMB, m_B1_C3a_t, m_B1_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 19 23 2 16 1 50 h_WR, ev_m a b dt e3 zp b2 83 103 86 43 5 172 h_b2, ev_m a b dt e3 zp dmm 49 52 86 43 5 121 h_dmm, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3a_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 172 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_dmm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 121 = dmm) (h_dp : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 155 = dp) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_tmS : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C3a_hqt hp_B1_C3a_hqt chk_B1_C3a_hqt
  simp only [hn_B1_C3a_hqt, hp_B1_C3a_hqt, m_B1_C3a_Mt1, m_B1_C3a_UB, m_B1_C3a_WRdt, m_B1_C3a_b2, m_B1_C3a_dm, m_B1_C3a_dmm, m_B1_C3a_dp, m_B1_C3a_s, m_B1_C3a_t, m_B1_C3a_tmS, m_B1_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 172 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp dmm 49 52 86 43 5 121 h_dmm, ev_m a b dt e3 zp dp 49 52 86 43 5 155 h_dp, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp tmS 40 48 31 24 2 79 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3a_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 172 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_dmm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 121 = dmm) (h_dp : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 155 = dp) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C3a_hqlo hp_B1_C3a_hqlo chk_B1_C3a_hqlo
  simp only [hn_B1_C3a_hqlo, hp_B1_C3a_hqlo, m_B1_C3a_Mt1, m_B1_C3a_UB, m_B1_C3a_WRdt, m_B1_C3a_b2, m_B1_C3a_dm, m_B1_C3a_dmm, m_B1_C3a_dp, m_B1_C3a_s, m_B1_C3a_sMB, m_B1_C3a_t, m_B1_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 172 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp dmm 49 52 86 43 5 121 h_dmm, ev_m a b dt e3 zp dp 49 52 86 43 5 155 h_dp, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3a_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 172 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_dmm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 121 = dmm) (h_dp : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 155 = dp) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_tmS : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B1_C3a_hat hp_B1_C3a_hat chk_B1_C3a_hat
  simp only [hn_B1_C3a_hat, hp_B1_C3a_hat, m_B1_C3a_Mt1, m_B1_C3a_UB, m_B1_C3a_WRdt, m_B1_C3a_b2, m_B1_C3a_dm, m_B1_C3a_dmm, m_B1_C3a_dp, m_B1_C3a_s, m_B1_C3a_t, m_B1_C3a_tmS, m_B1_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 172 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp dmm 49 52 86 43 5 121 h_dmm, ev_m a b dt e3 zp dp 49 52 86 43 5 155 h_dp, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp tmS 40 48 31 24 2 79 h_tmS, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3a_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 43 * a + 55 * b + 55 * dt + 19 * e3 + 3 * zp + 110 = Mt1) (h_UB : 3 * a + 4 * b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB) (h_WRdt : 19 * a + 23 * b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt) (h_b2 : 83 * a + 103 * b + 86 * dt + 43 * e3 + 5 * zp + 172 = b2) (h_dm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 138 = dm) (h_dmm : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 121 = dmm) (h_dp : 49 * a + 52 * b + 86 * dt + 43 * e3 + 5 * zp + 155 = dp) (h_s : 60 * a + 72 * b + 55 * dt + 19 * e3 + 3 * zp + 144 = s) (h_sMB : 103 * a + 127 * b + 110 * dt + 38 * e3 + 6 * zp + 254 = sMB) (h_t : 40 * a + 48 * b + 31 * dt + 24 * e3 + 2 * zp + 96 = t) (h_vB : 1 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B1_C3a_halo hp_B1_C3a_halo chk_B1_C3a_halo
  simp only [hn_B1_C3a_halo, hp_B1_C3a_halo, m_B1_C3a_Mt1, m_B1_C3a_UB, m_B1_C3a_WRdt, m_B1_C3a_b2, m_B1_C3a_dm, m_B1_C3a_dmm, m_B1_C3a_dp, m_B1_C3a_s, m_B1_C3a_sMB, m_B1_C3a_t, m_B1_C3a_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 43 55 55 19 3 110 h_Mt1, ev_m a b dt e3 zp UB 3 4 0 0 0 5 h_UB, ev_m a b dt e3 zp WRdt 19 23 18 16 1 74 h_WRdt, ev_m a b dt e3 zp b2 83 103 86 43 5 172 h_b2, ev_m a b dt e3 zp dm 49 52 86 43 5 138 h_dm, ev_m a b dt e3 zp dmm 49 52 86 43 5 121 h_dmm, ev_m a b dt e3 zp dp 49 52 86 43 5 155 h_dp, ev_m a b dt e3 zp s 60 72 55 19 3 144 h_s, ev_m a b dt e3 zp sMB 103 127 110 38 6 254 h_sMB, ev_m a b dt e3 zp t 40 48 31 24 2 96 h_t, ev_m a b dt e3 zp vB 1 1 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B1_C3b_Mt1 : P5 → P5 := mulLin5 55 12 55 19 3 122
def m_B1_C3b_UB : P5 → P5 := mulLin5 4 1 0 0 0 6
def m_B1_C3b_WR : P5 → P5 := mulLin5 23 3 2 16 1 77
def m_B1_C3b_WRdt : P5 → P5 := mulLin5 23 3 18 16 1 101
def m_B1_C3b_b2 : P5 → P5 := mulLin5 103 20 86 43 5 192
def m_B1_C3b_dm : P5 → P5 := mulLin5 52 3 86 43 5 141
def m_B1_C3b_dmm : P5 → P5 := mulLin5 52 3 86 43 5 124
def m_B1_C3b_dp : P5 → P5 := mulLin5 52 3 86 43 5 158
def m_B1_C3b_s : P5 → P5 := mulLin5 72 12 55 19 3 156
def m_B1_C3b_sMB : P5 → P5 := mulLin5 127 24 110 38 6 278
def m_B1_C3b_t : P5 → P5 := mulLin5 48 8 31 24 2 104
def m_B1_C3b_tmS : P5 → P5 := mulLin5 48 8 31 24 2 87
def m_B1_C3b_vB : P5 → P5 := mulLin5 1 0 0 0 0 2

def hn_B1_C3b_gt : P5 := (add5 (add5 (fsc5 68 (m_B1_C3b_WR (m_B1_C3b_b2 (m_B1_C3b_s one5)))) (fsc5 544 (m_B1_C3b_b2 (m_B1_C3b_sMB (m_B1_C3b_vB one5))))) (fsc5 96 (m_B1_C3b_b2 (m_B1_C3b_t (m_B1_C3b_tmS (m_B1_C3b_vB one5))))))
def hp_B1_C3b_gt : P5 := (add5 (fsc5 4 (m_B1_C3b_WR (m_B1_C3b_dmm (m_B1_C3b_s (m_B1_C3b_t one5))))) (fsc5 32 (m_B1_C3b_dmm (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_vB one5))))))
theorem chk_B1_C3b_gt : le5 hn_B1_C3b_gt hp_B1_C3b_gt = true := by rfl
def hn_B1_C3b_glo : P5 := (add5 (add5 (fsc5 272 (m_B1_C3b_WR (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_s (m_B1_C3b_s one5)))))) (fsc5 2176 (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_vB one5))))))) (fsc5 96 (m_B1_C3b_b2 (m_B1_C3b_sMB (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_t (m_B1_C3b_vB one5))))))))
def hp_B1_C3b_glo : P5 := (add5 (add5 (fsc5 3264 (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_vB one5)))))) (fsc5 8 (m_B1_C3b_WR (m_B1_C3b_dmm (m_B1_C3b_s (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_t one5)))))))) (fsc5 64 (m_B1_C3b_dmm (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_vB one5))))))))
theorem chk_B1_C3b_glo : le5 hn_B1_C3b_glo hp_B1_C3b_glo = true := by rfl
def hn_B1_C3b_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_s one5))))) (fsc5 3264 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_t (m_B1_C3b_vB one5))))))) (fsc5 19652 (m_B1_C3b_UB (m_B1_C3b_WRdt (m_B1_C3b_b2 (m_B1_C3b_tmS (m_B1_C3b_vB one5)))))))
def hp_B1_C3b_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_vB one5))))) (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dp (m_B1_C3b_s (m_B1_C3b_t one5))))))) (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_dmm (m_B1_C3b_dmm (m_B1_C3b_s (m_B1_C3b_t one5)))))))
theorem chk_B1_C3b_hqt : le5 hn_B1_C3b_hqt hp_B1_C3b_hqt = true := by rfl
def hn_B1_C3b_hqlo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_s (m_B1_C3b_s one5)))))) (fsc5 3264 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_vB one5)))))))) (fsc5 19652 (m_B1_C3b_UB (m_B1_C3b_WRdt (m_B1_C3b_b2 (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_vB one5))))))))
def hp_B1_C3b_hqlo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_s (m_B1_C3b_vB one5)))))) (fsc5 668168 (m_B1_C3b_UB (m_B1_C3b_WRdt (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_vB one5))))))) (add5 (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dp (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_t one5))))))) (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_dmm (m_B1_C3b_dmm (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_t one5)))))))))
theorem chk_B1_C3b_hqlo : le5 hn_B1_C3b_hqlo hp_B1_C3b_hqlo = true := by rfl
def hn_B1_C3b_hat : P5 := (add5 (add5 (fsc5 3264 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_s one5))))) (fsc5 3264 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_t (m_B1_C3b_vB one5))))))) (fsc5 19652 (m_B1_C3b_UB (m_B1_C3b_WRdt (m_B1_C3b_b2 (m_B1_C3b_tmS (m_B1_C3b_vB one5)))))))
def hp_B1_C3b_hat : P5 := (add5 (add5 (fsc5 55488 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_vB one5))))) (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dp (m_B1_C3b_s (m_B1_C3b_t one5))))))) (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_dmm (m_B1_C3b_dmm (m_B1_C3b_s (m_B1_C3b_t one5)))))))
theorem chk_B1_C3b_hat : le5 hn_B1_C3b_hat hp_B1_C3b_hat = true := by rfl
def hn_B1_C3b_halo : P5 := (add5 (add5 (fsc5 6528 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_s (m_B1_C3b_s one5)))))) (fsc5 3264 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_vB one5)))))))) (fsc5 19652 (m_B1_C3b_UB (m_B1_C3b_WRdt (m_B1_C3b_b2 (m_B1_C3b_sMB (m_B1_C3b_t (m_B1_C3b_vB one5))))))))
def hp_B1_C3b_halo : P5 := (add5 (add5 (fsc5 110976 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dm (m_B1_C3b_s (m_B1_C3b_vB one5)))))) (fsc5 668168 (m_B1_C3b_UB (m_B1_C3b_WRdt (m_B1_C3b_b2 (m_B1_C3b_s (m_B1_C3b_vB one5))))))) (add5 (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_b2 (m_B1_C3b_dp (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_t one5))))))) (fsc5 48 (m_B1_C3b_Mt1 (m_B1_C3b_dmm (m_B1_C3b_dmm (m_B1_C3b_s (m_B1_C3b_sMB (m_B1_C3b_t one5)))))))))
theorem chk_B1_C3b_halo : le5 hn_B1_C3b_halo hp_B1_C3b_halo = true := by rfl

theorem cert_B1_C3b_gt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_WR : 23 * a + 3 * b + 2 * dt + 16 * e3 + 1 * zp + 77 = WR) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = b2) (h_dmm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 124 = dmm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_tmS : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dmm : Int) * t - 68 * b2; 4 * (vB : Int) * (6 * t * D1 - 2 * sMB * S1) ≤ (s : Int) * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C3b_gt hp_B1_C3b_gt chk_B1_C3b_gt
  simp only [hn_B1_C3b_gt, hp_B1_C3b_gt, m_B1_C3b_WR, m_B1_C3b_b2, m_B1_C3b_dmm, m_B1_C3b_s, m_B1_C3b_sMB, m_B1_C3b_t, m_B1_C3b_tmS, m_B1_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 23 3 2 16 1 77 h_WR, ev_m a b dt e3 zp b2 103 20 86 43 5 192 h_b2, ev_m a b dt e3 zp dmm 52 3 86 43 5 124 h_dmm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp tmS 48 8 31 24 2 87 h_tmS, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3b_glo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (WR : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_WR : 23 * a + 3 * b + 2 * dt + 16 * e3 + 1 * zp + 77 = WR) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = b2) (h_dmm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 124 = dmm) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let S1 := 4 * (dmm : Int) * (t * sMB) - 68 * b2 * (2 * s); 4 * (vB : Int) * (6 * (t * sMB) * D1 - 2 * (2 * (s : Int)) * sMB * S1) ≤ (2 * s) * s * S1 * WR := by
  have h := le5_sound a b dt e3 zp hn_B1_C3b_glo hp_B1_C3b_glo chk_B1_C3b_glo
  simp only [hn_B1_C3b_glo, hp_B1_C3b_glo, m_B1_C3b_WR, m_B1_C3b_b2, m_B1_C3b_dmm, m_B1_C3b_s, m_B1_C3b_sMB, m_B1_C3b_t, m_B1_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp WR 23 3 2 16 1 77 h_WR, ev_m a b dt e3 zp b2 103 20 86 43 5 192 h_b2, ev_m a b dt e3 zp dmm 52 3 86 43 5 124 h_dmm, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3b_hqt (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_dmm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 124 = dmm) (h_dp : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 158 = dp) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_tmS : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * t - (68 * b2 * dm - 1156 * b2 * vB); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C3b_hqt hp_B1_C3b_hqt chk_B1_C3b_hqt
  simp only [hn_B1_C3b_hqt, hp_B1_C3b_hqt, m_B1_C3b_Mt1, m_B1_C3b_UB, m_B1_C3b_WRdt, m_B1_C3b_b2, m_B1_C3b_dm, m_B1_C3b_dmm, m_B1_C3b_dp, m_B1_C3b_s, m_B1_C3b_t, m_B1_C3b_tmS, m_B1_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 192 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp dmm 52 3 86 43 5 124 h_dmm, ev_m a b dt e3 zp dp 52 3 86 43 5 158 h_dp, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp tmS 48 8 31 24 2 87 h_tmS, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3b_hqlo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_dmm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 124 = dmm) (h_dp : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 158 = dp) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2 * vB) * (t * sMB) - (68 * b2 * dm - 1156 * b2 * vB) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound a b dt e3 zp hn_B1_C3b_hqlo hp_B1_C3b_hqlo chk_B1_C3b_hqlo
  simp only [hn_B1_C3b_hqlo, hp_B1_C3b_hqlo, m_B1_C3b_Mt1, m_B1_C3b_UB, m_B1_C3b_WRdt, m_B1_C3b_b2, m_B1_C3b_dm, m_B1_C3b_dmm, m_B1_C3b_dp, m_B1_C3b_s, m_B1_C3b_sMB, m_B1_C3b_t, m_B1_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 192 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp dmm 52 3 86 43 5 124 h_dmm, ev_m a b dt e3 zp dp 52 3 86 43 5 158 h_dp, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3b_hat (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_dmm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 124 = dmm) (h_dp : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 158 = dp) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_tmS : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * t - (68 * s * b2 * dm - 1156 * b2 * vB * dm); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B1_C3b_hat hp_B1_C3b_hat chk_B1_C3b_hat
  simp only [hn_B1_C3b_hat, hp_B1_C3b_hat, m_B1_C3b_Mt1, m_B1_C3b_UB, m_B1_C3b_WRdt, m_B1_C3b_b2, m_B1_C3b_dm, m_B1_C3b_dmm, m_B1_C3b_dp, m_B1_C3b_s, m_B1_C3b_t, m_B1_C3b_tmS, m_B1_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 192 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp dmm 52 3 86 43 5 124 h_dmm, ev_m a b dt e3 zp dp 52 3 86 43 5 158 h_dp, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp tmS 48 8 31 24 2 87 h_tmS, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B1_C3b_halo (a : Nat) (b : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (Mt1 : Nat) (UB : Nat) (WRdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (sMB : Nat) (t : Nat) (vB : Nat) (h_Mt1 : 55 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 122 = Mt1) (h_UB : 4 * a + 1 * b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB) (h_WRdt : 23 * a + 3 * b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt) (h_b2 : 103 * a + 20 * b + 86 * dt + 43 * e3 + 5 * zp + 192 = b2) (h_dm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 141 = dm) (h_dmm : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 124 = dmm) (h_dp : 52 * a + 3 * b + 86 * dt + 43 * e3 + 5 * zp + 158 = dp) (h_s : 72 * a + 12 * b + 55 * dt + 19 * e3 + 3 * zp + 156 = s) (h_sMB : 127 * a + 24 * b + 110 * dt + 38 * e3 + 6 * zp + 278 = sMB) (h_t : 48 * a + 8 * b + 31 * dt + 24 * e3 + 2 * zp + 104 = t) (h_vB : 1 * a + 0 * b + 0 * dt + 0 * e3 + 0 * zp + 2 = vB) :
    let D1 := 4 * (b2 : Int) * (t * sMB) - 68 * b2 * (2 * s); let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * vB * dm) * (t * sMB) - (68 * s * b2 * dm - 1156 * b2 * vB * dm) * (2 * s); 4913 * (UB : Int) * vB * WRdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound a b dt e3 zp hn_B1_C3b_halo hp_B1_C3b_halo chk_B1_C3b_halo
  simp only [hn_B1_C3b_halo, hp_B1_C3b_halo, m_B1_C3b_Mt1, m_B1_C3b_UB, m_B1_C3b_WRdt, m_B1_C3b_b2, m_B1_C3b_dm, m_B1_C3b_dmm, m_B1_C3b_dp, m_B1_C3b_s, m_B1_C3b_sMB, m_B1_C3b_t, m_B1_C3b_vB, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m a b dt e3 zp Mt1 55 12 55 19 3 122 h_Mt1, ev_m a b dt e3 zp UB 4 1 0 0 0 6 h_UB, ev_m a b dt e3 zp WRdt 23 3 18 16 1 101 h_WRdt, ev_m a b dt e3 zp b2 103 20 86 43 5 192 h_b2, ev_m a b dt e3 zp dm 52 3 86 43 5 141 h_dm, ev_m a b dt e3 zp dmm 52 3 86 43 5 124 h_dmm, ev_m a b dt e3 zp dp 52 3 86 43 5 158 h_dp, ev_m a b dt e3 zp s 72 12 55 19 3 156 h_s, ev_m a b dt e3 zp sMB 127 24 110 38 6 278 h_sMB, ev_m a b dt e3 zp t 48 8 31 24 2 104 h_t, ev_m a b dt e3 zp vB 1 0 0 0 0 2 h_vB] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B2_0_Mt : P5 → P5 := mulLin5 12 55 19 3 0 50
def m_B2_0_Mt1 : P5 → P5 := mulLin5 12 55 19 3 0 67
def m_B2_0_UB : P5 → P5 := mulLin5 1 0 0 0 0 2
def m_B2_0_W : P5 → P5 := mulLin5 5 2 16 1 0 12
def m_B2_0_Wdt : P5 → P5 := mulLin5 5 18 16 1 0 36
def m_B2_0_b2 : P5 → P5 := mulLin5 20 86 43 5 0 106
def m_B2_0_dm : P5 → P5 := mulLin5 3 86 43 5 0 89
def m_B2_0_s : P5 → P5 := mulLin5 12 55 19 3 0 84
def m_B2_0_t : P5 → P5 := mulLin5 8 31 24 2 0 56
def m_B2_0_tmS : P5 → P5 := mulLin5 8 31 24 2 0 39
def m_B2_0_w : P5 → P5 := mulLin5 23 172 86 10 0 195

def hn_B2_0_wlt : P5 := (add5 one5 (fsc5 17 (m_B2_0_w one5)))
def hp_B2_0_wlt : P5 := (add5 (fsc5 34 (m_B2_0_dm one5)) (m_B2_0_Mt (m_B2_0_dm one5)))
theorem chk_B2_0_wlt : le5 hn_B2_0_wlt hp_B2_0_wlt = true := by rfl
def hn_B2_0_b2pos : P5 := one5
def hp_B2_0_b2pos : P5 := (m_B2_0_b2 one5)
theorem chk_B2_0_b2pos : le5 hn_B2_0_b2pos hp_B2_0_b2pos = true := by rfl
def hn_B2_0_dmm : P5 := one5
def hp_B2_0_dmm : P5 := (m_B2_0_dm one5)
theorem chk_B2_0_dmm : le5 hn_B2_0_dmm hp_B2_0_dmm = true := by rfl
def hn_B2_0_D1t : P5 := one5
def hp_B2_0_D1t : P5 := (fsc5 4 (m_B2_0_b2 (m_B2_0_tmS one5)))
theorem chk_B2_0_D1t : le5 hn_B2_0_D1t hp_B2_0_D1t = true := by rfl
def hn_B2_0_S1t : P5 := (add5 one5 (fsc5 68 (m_B2_0_b2 one5)))
def hp_B2_0_S1t : P5 := (fsc5 4 (m_B2_0_dm (m_B2_0_t one5)))
theorem chk_B2_0_S1t : le5 hn_B2_0_S1t hp_B2_0_S1t = true := by rfl
def hn_B2_0_wj : P5 := (fsc5 17 (m_B2_0_w one5))
def hp_B2_0_wj : P5 := (m_B2_0_dm (m_B2_0_t one5))
theorem chk_B2_0_wj : le5 hn_B2_0_wj hp_B2_0_wj = true := by rfl
def hn_B2_0_bqt : P5 := (add5 (add5 one5 (fsc5 68 (m_B2_0_b2 (m_B2_0_dm one5)))) (fsc5 68 (m_B2_0_b2 (m_B2_0_t one5))))
def hp_B2_0_bqt : P5 := (add5 (add5 (fsc5 1156 (m_B2_0_b2 one5)) (m_B2_0_b2 (m_B2_0_dm (m_B2_0_t one5)))) (m_B2_0_dm (m_B2_0_dm (m_B2_0_t one5))))
theorem chk_B2_0_bqt : le5 hn_B2_0_bqt hp_B2_0_bqt = true := by rfl
def hn_B2_0_bat : P5 := (add5 (add5 one5 (fsc5 68 (m_B2_0_b2 (m_B2_0_dm (m_B2_0_s one5))))) (fsc5 68 (m_B2_0_b2 (m_B2_0_dm (m_B2_0_t one5)))))
def hp_B2_0_bat : P5 := (add5 (add5 (fsc5 1156 (m_B2_0_b2 (m_B2_0_dm one5))) (m_B2_0_b2 (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5))))) (m_B2_0_dm (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5)))))
theorem chk_B2_0_bat : le5 hn_B2_0_bat hp_B2_0_bat = true := by rfl
def hn_B2_0_tailt : P5 := (add5 (fsc5 68 (m_B2_0_b2 (m_B2_0_s one5))) (fsc5 68 (m_B2_0_b2 (m_B2_0_tmS one5))))
def hp_B2_0_tailt : P5 := (fsc5 4 (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5))))
theorem chk_B2_0_tailt : le5 hn_B2_0_tailt hp_B2_0_tailt = true := by rfl
def hn_B2_0_gt : P5 := (add5 (add5 (fsc5 1088 (m_B2_0_b2 (m_B2_0_s one5))) (fsc5 68 (m_B2_0_W (m_B2_0_b2 (m_B2_0_s one5))))) (fsc5 96 (m_B2_0_b2 (m_B2_0_t (m_B2_0_tmS one5)))))
def hp_B2_0_gt : P5 := (add5 (fsc5 64 (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5)))) (fsc5 4 (m_B2_0_W (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5))))))
theorem chk_B2_0_gt : le5 hn_B2_0_gt hp_B2_0_gt = true := by rfl
def hn_B2_0_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_dm (m_B2_0_s one5))))) (fsc5 3264 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_s (m_B2_0_t one5)))))) (fsc5 19652 (m_B2_0_UB (m_B2_0_Wdt (m_B2_0_b2 (m_B2_0_tmS one5))))))
def hp_B2_0_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_s one5)))) (fsc5 48 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5))))))) (fsc5 48 (m_B2_0_Mt1 (m_B2_0_dm (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5)))))))
theorem chk_B2_0_hqt : le5 hn_B2_0_hqt hp_B2_0_hqt = true := by rfl
def hn_B2_0_hat : P5 := (add5 (add5 (fsc5 3264 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_dm (m_B2_0_s one5))))) (fsc5 3264 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_dm (m_B2_0_t one5)))))) (fsc5 19652 (m_B2_0_UB (m_B2_0_Wdt (m_B2_0_b2 (m_B2_0_tmS one5))))))
def hp_B2_0_hat : P5 := (add5 (add5 (fsc5 55488 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_dm one5)))) (fsc5 48 (m_B2_0_Mt1 (m_B2_0_b2 (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5))))))) (fsc5 48 (m_B2_0_Mt1 (m_B2_0_dm (m_B2_0_dm (m_B2_0_s (m_B2_0_t one5)))))))
theorem chk_B2_0_hat : le5 hn_B2_0_hat hp_B2_0_hat = true := by rfl

theorem cert_B2_0_wlt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt : Nat) (dm : Nat) (w : Nat) (h_Mt : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 50 = Mt) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_w : 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 195 = w) :
    17 * (w : Int) < ((Mt : Int) + 34) * dm := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_wlt hp_B2_0_wlt chk_B2_0_wlt
  simp only [hn_B2_0_wlt, hp_B2_0_wlt, m_B2_0_Mt, m_B2_0_dm, m_B2_0_w, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 Mt 12 55 19 3 0 50 h_Mt, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 w 23 172 86 10 0 195 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_b2pos (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) :
    1 ≤ (b2 : Int) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_b2pos hp_B2_0_b2pos chk_B2_0_b2pos
  simp only [hn_B2_0_b2pos, hp_B2_0_b2pos, m_B2_0_b2, one5, ev5_c5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_dmm (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (dm : Nat) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) :
    1 ≤ (dm : Int) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_dmm hp_B2_0_dmm chk_B2_0_dmm
  simp only [hn_B2_0_dmm, hp_B2_0_dmm, m_B2_0_dm, one5, ev5_c5, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_D1t (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (tmS : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    1 ≤ 4 * (b2 : Int) * tmS := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_D1t hp_B2_0_D1t chk_B2_0_D1t
  simp only [hn_B2_0_D1t, hp_B2_0_D1t, m_B2_0_b2, m_B2_0_tmS, one5, ev5_c5, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_S1t (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dm : Nat) (t : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) :
    1 ≤ 4 * (dm : Int) * t - 68 * b2 := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_S1t hp_B2_0_S1t chk_B2_0_S1t
  simp only [hn_B2_0_S1t, hp_B2_0_S1t, m_B2_0_b2, m_B2_0_dm, m_B2_0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_wj (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (dm : Nat) (t : Nat) (w : Nat) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_w : 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 195 = w) :
    17 * (w : Int) ≤ t * dm := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_wj hp_B2_0_wj chk_B2_0_wj
  simp only [hn_B2_0_wj, hp_B2_0_wj, m_B2_0_dm, m_B2_0_t, m_B2_0_w, one5, ev5_c5, ev5_fsc5, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 w 23 172 86 10 0 195 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_bqt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dm : Nat) (t : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) :
    1 ≤ ((b2 : Int) * dm + dm * dm - 68 * b2) * t - (68 * b2 * dm - 1156 * b2) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_bqt hp_B2_0_bqt chk_B2_0_bqt
  simp only [hn_B2_0_bqt, hp_B2_0_bqt, m_B2_0_b2, m_B2_0_dm, m_B2_0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_bat (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) :
    1 ≤ ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * dm) * t - (68 * s * b2 * dm - 1156 * b2 * dm) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_bat hp_B2_0_bat chk_B2_0_bat
  simp only [hn_B2_0_bat, hp_B2_0_bat, m_B2_0_b2, m_B2_0_dm, m_B2_0_s, m_B2_0_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_tailt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    17 * (4 * (b2 : Int) * tmS) ≤ (s : Int) * (4 * dm * t - 68 * b2) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_tailt hp_B2_0_tailt chk_B2_0_tailt
  simp only [hn_B2_0_tailt, hp_B2_0_tailt, m_B2_0_b2, m_B2_0_dm, m_B2_0_s, m_B2_0_t, m_B2_0_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_gt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (W : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_W : 5 * u1 + 2 * dt + 16 * e3 + 1 * zp + 0 * u_z1 + 12 = W) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dm : Int) * t - 68 * b2; 4 * (6 * t * D1 - 2 * (2 * s) * S1) ≤ (s : Int) * S1 * W := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_gt hp_B2_0_gt chk_B2_0_gt
  simp only [hn_B2_0_gt, hp_B2_0_gt, m_B2_0_W, m_B2_0_b2, m_B2_0_dm, m_B2_0_s, m_B2_0_t, m_B2_0_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 W 5 2 16 1 0 12 h_W, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_hqt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt1 : Nat) (UB : Nat) (Wdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_Mt1 : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 67 = Mt1) (h_UB : 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 2 = UB) (h_Wdt : 5 * u1 + 18 * dt + 16 * e3 + 1 * zp + 0 * u_z1 + 36 = Wdt) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dm + dm * dm - 68 * b2) * t - (68 * b2 * dm - 1156 * b2); 4913 * (UB : Int) * Wdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_hqt hp_B2_0_hqt chk_B2_0_hqt
  simp only [hn_B2_0_hqt, hp_B2_0_hqt, m_B2_0_Mt1, m_B2_0_UB, m_B2_0_Wdt, m_B2_0_b2, m_B2_0_dm, m_B2_0_s, m_B2_0_t, m_B2_0_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 Mt1 12 55 19 3 0 67 h_Mt1, ev_m u1 dt e3 zp u_z1 UB 1 0 0 0 0 2 h_UB, ev_m u1 dt e3 zp u_z1 Wdt 5 18 16 1 0 36 h_Wdt, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_0_hat (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt1 : Nat) (UB : Nat) (Wdt : Nat) (b2 : Nat) (dm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_Mt1 : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 67 = Mt1) (h_UB : 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 2 = UB) (h_Wdt : 5 * u1 + 18 * dt + 16 * e3 + 1 * zp + 0 * u_z1 + 36 = Wdt) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dm + dm * dm) - 68 * b2 * dm) * t - (68 * s * b2 * dm - 1156 * b2 * dm); 4913 * (UB : Int) * Wdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_0_hat hp_B2_0_hat chk_B2_0_hat
  simp only [hn_B2_0_hat, hp_B2_0_hat, m_B2_0_Mt1, m_B2_0_UB, m_B2_0_Wdt, m_B2_0_b2, m_B2_0_dm, m_B2_0_s, m_B2_0_t, m_B2_0_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 Mt1 12 55 19 3 0 67 h_Mt1, ev_m u1 dt e3 zp u_z1 UB 1 0 0 0 0 2 h_UB, ev_m u1 dt e3 zp u_z1 Wdt 5 18 16 1 0 36 h_Wdt, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 106 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

def m_B2_1_Mt1 : P5 → P5 := mulLin5 12 55 19 3 0 67
def m_B2_1_UB : P5 → P5 := mulLin5 1 0 0 0 0 2
def m_B2_1_W : P5 → P5 := mulLin5 5 2 16 1 0 12
def m_B2_1_Wdt : P5 → P5 := mulLin5 5 18 16 1 0 36
def m_B2_1_b2 : P5 → P5 := mulLin5 20 86 43 5 0 89
def m_B2_1_dm : P5 → P5 := mulLin5 3 86 43 5 0 89
def m_B2_1_dmm : P5 → P5 := mulLin5 3 86 43 5 0 72
def m_B2_1_dp : P5 → P5 := mulLin5 3 86 43 5 0 106
def m_B2_1_s : P5 → P5 := mulLin5 12 55 19 3 0 84
def m_B2_1_t : P5 → P5 := mulLin5 8 31 24 2 0 56
def m_B2_1_tmS : P5 → P5 := mulLin5 8 31 24 2 0 39
def m_B2_1_w : P5 → P5 := mulLin5 23 172 86 10 0 195

def hn_B2_1_b2pos : P5 := one5
def hp_B2_1_b2pos : P5 := (m_B2_1_b2 one5)
theorem chk_B2_1_b2pos : le5 hn_B2_1_b2pos hp_B2_1_b2pos = true := by rfl
def hn_B2_1_dmm : P5 := one5
def hp_B2_1_dmm : P5 := (m_B2_1_dmm one5)
theorem chk_B2_1_dmm : le5 hn_B2_1_dmm hp_B2_1_dmm = true := by rfl
def hn_B2_1_D1t : P5 := one5
def hp_B2_1_D1t : P5 := (fsc5 4 (m_B2_1_b2 (m_B2_1_tmS one5)))
theorem chk_B2_1_D1t : le5 hn_B2_1_D1t hp_B2_1_D1t = true := by rfl
def hn_B2_1_S1t : P5 := (add5 one5 (fsc5 68 (m_B2_1_b2 one5)))
def hp_B2_1_S1t : P5 := (fsc5 4 (m_B2_1_dmm (m_B2_1_t one5)))
theorem chk_B2_1_S1t : le5 hn_B2_1_S1t hp_B2_1_S1t = true := by rfl
def hn_B2_1_wj : P5 := (fsc5 17 (m_B2_1_w one5))
def hp_B2_1_wj : P5 := (m_B2_1_dm (m_B2_1_t one5))
theorem chk_B2_1_wj : le5 hn_B2_1_wj hp_B2_1_wj = true := by rfl
def hn_B2_1_bqt : P5 := (add5 (add5 one5 (fsc5 68 (m_B2_1_b2 (m_B2_1_dm one5)))) (fsc5 68 (m_B2_1_b2 (m_B2_1_t one5))))
def hp_B2_1_bqt : P5 := (add5 (add5 (fsc5 1156 (m_B2_1_b2 one5)) (m_B2_1_b2 (m_B2_1_dp (m_B2_1_t one5)))) (m_B2_1_dmm (m_B2_1_dmm (m_B2_1_t one5))))
theorem chk_B2_1_bqt : le5 hn_B2_1_bqt hp_B2_1_bqt = true := by rfl
def hn_B2_1_bat : P5 := (add5 (add5 one5 (fsc5 68 (m_B2_1_b2 (m_B2_1_dm (m_B2_1_s one5))))) (fsc5 68 (m_B2_1_b2 (m_B2_1_dm (m_B2_1_t one5)))))
def hp_B2_1_bat : P5 := (add5 (add5 (fsc5 1156 (m_B2_1_b2 (m_B2_1_dm one5))) (m_B2_1_b2 (m_B2_1_dp (m_B2_1_s (m_B2_1_t one5))))) (m_B2_1_dmm (m_B2_1_dmm (m_B2_1_s (m_B2_1_t one5)))))
theorem chk_B2_1_bat : le5 hn_B2_1_bat hp_B2_1_bat = true := by rfl
def hn_B2_1_tailt : P5 := (add5 (fsc5 68 (m_B2_1_b2 (m_B2_1_s one5))) (fsc5 68 (m_B2_1_b2 (m_B2_1_tmS one5))))
def hp_B2_1_tailt : P5 := (fsc5 4 (m_B2_1_dmm (m_B2_1_s (m_B2_1_t one5))))
theorem chk_B2_1_tailt : le5 hn_B2_1_tailt hp_B2_1_tailt = true := by rfl
def hn_B2_1_gt : P5 := (add5 (add5 (fsc5 1088 (m_B2_1_b2 (m_B2_1_s one5))) (fsc5 68 (m_B2_1_W (m_B2_1_b2 (m_B2_1_s one5))))) (fsc5 96 (m_B2_1_b2 (m_B2_1_t (m_B2_1_tmS one5)))))
def hp_B2_1_gt : P5 := (add5 (fsc5 64 (m_B2_1_dmm (m_B2_1_s (m_B2_1_t one5)))) (fsc5 4 (m_B2_1_W (m_B2_1_dmm (m_B2_1_s (m_B2_1_t one5))))))
theorem chk_B2_1_gt : le5 hn_B2_1_gt hp_B2_1_gt = true := by rfl
def hn_B2_1_hqt : P5 := (add5 (add5 (fsc5 3264 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_dm (m_B2_1_s one5))))) (fsc5 3264 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_s (m_B2_1_t one5)))))) (fsc5 19652 (m_B2_1_UB (m_B2_1_Wdt (m_B2_1_b2 (m_B2_1_tmS one5))))))
def hp_B2_1_hqt : P5 := (add5 (add5 (fsc5 55488 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_s one5)))) (fsc5 48 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_dp (m_B2_1_s (m_B2_1_t one5))))))) (fsc5 48 (m_B2_1_Mt1 (m_B2_1_dmm (m_B2_1_dmm (m_B2_1_s (m_B2_1_t one5)))))))
theorem chk_B2_1_hqt : le5 hn_B2_1_hqt hp_B2_1_hqt = true := by rfl
def hn_B2_1_hat : P5 := (add5 (add5 (fsc5 3264 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_dm (m_B2_1_s one5))))) (fsc5 3264 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_dm (m_B2_1_t one5)))))) (fsc5 19652 (m_B2_1_UB (m_B2_1_Wdt (m_B2_1_b2 (m_B2_1_tmS one5))))))
def hp_B2_1_hat : P5 := (add5 (add5 (fsc5 55488 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_dm one5)))) (fsc5 48 (m_B2_1_Mt1 (m_B2_1_b2 (m_B2_1_dp (m_B2_1_s (m_B2_1_t one5))))))) (fsc5 48 (m_B2_1_Mt1 (m_B2_1_dmm (m_B2_1_dmm (m_B2_1_s (m_B2_1_t one5)))))))
theorem chk_B2_1_hat : le5 hn_B2_1_hat hp_B2_1_hat = true := by rfl

theorem cert_B2_1_b2pos (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) :
    1 ≤ (b2 : Int) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_b2pos hp_B2_1_b2pos chk_B2_1_b2pos
  simp only [hn_B2_1_b2pos, hp_B2_1_b2pos, m_B2_1_b2, one5, ev5_c5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_dmm (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (dmm : Nat) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) :
    1 ≤ (dmm : Int) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_dmm hp_B2_1_dmm chk_B2_1_dmm
  simp only [hn_B2_1_dmm, hp_B2_1_dmm, m_B2_1_dmm, one5, ev5_c5, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_D1t (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (tmS : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    1 ≤ 4 * (b2 : Int) * tmS := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_D1t hp_B2_1_D1t chk_B2_1_D1t
  simp only [hn_B2_1_D1t, hp_B2_1_D1t, m_B2_1_b2, m_B2_1_tmS, one5, ev5_c5, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_S1t (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dmm : Nat) (t : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) :
    1 ≤ 4 * (dmm : Int) * t - 68 * b2 := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_S1t hp_B2_1_S1t chk_B2_1_S1t
  simp only [hn_B2_1_S1t, hp_B2_1_S1t, m_B2_1_b2, m_B2_1_dmm, m_B2_1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_wj (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (dm : Nat) (t : Nat) (w : Nat) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_w : 23 * u1 + 172 * dt + 86 * e3 + 10 * zp + 0 * u_z1 + 195 = w) :
    17 * (w : Int) ≤ t * dm := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_wj hp_B2_1_wj chk_B2_1_wj
  simp only [hn_B2_1_wj, hp_B2_1_wj, m_B2_1_dm, m_B2_1_t, m_B2_1_w, one5, ev5_c5, ev5_fsc5, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 w 23 172 86 10 0 195 h_w] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_bqt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (t : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) (h_dp : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = dp) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) :
    1 ≤ ((b2 : Int) * dp + dmm * dmm - 68 * b2) * t - (68 * b2 * dm - 1156 * b2) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_bqt hp_B2_1_bqt chk_B2_1_bqt
  simp only [hn_B2_1_bqt, hp_B2_1_bqt, m_B2_1_b2, m_B2_1_dm, m_B2_1_dmm, m_B2_1_dp, m_B2_1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm, ev_m u1 dt e3 zp u_z1 dp 3 86 43 5 0 106 h_dp, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_bat (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) (h_dp : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = dp) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) :
    1 ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * dm) * t - (68 * s * b2 * dm - 1156 * b2 * dm) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_bat hp_B2_1_bat chk_B2_1_bat
  simp only [hn_B2_1_bat, hp_B2_1_bat, m_B2_1_b2, m_B2_1_dm, m_B2_1_dmm, m_B2_1_dp, m_B2_1_s, m_B2_1_t, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm, ev_m u1 dt e3 zp u_z1 dp 3 86 43 5 0 106 h_dp, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_tailt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    17 * (4 * (b2 : Int) * tmS) ≤ (s : Int) * (4 * dmm * t - 68 * b2) := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_tailt hp_B2_1_tailt chk_B2_1_tailt
  simp only [hn_B2_1_tailt, hp_B2_1_tailt, m_B2_1_b2, m_B2_1_dmm, m_B2_1_s, m_B2_1_t, m_B2_1_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_gt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (W : Nat) (b2 : Nat) (dmm : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_W : 5 * u1 + 2 * dt + 16 * e3 + 1 * zp + 0 * u_z1 + 12 = W) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    let D1 := 4 * (b2 : Int) * tmS; let S1 := 4 * (dmm : Int) * t - 68 * b2; 4 * (6 * t * D1 - 2 * (2 * s) * S1) ≤ (s : Int) * S1 * W := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_gt hp_B2_1_gt chk_B2_1_gt
  simp only [hn_B2_1_gt, hp_B2_1_gt, m_B2_1_W, m_B2_1_b2, m_B2_1_dmm, m_B2_1_s, m_B2_1_t, m_B2_1_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 W 5 2 16 1 0 12 h_W, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_hqt (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt1 : Nat) (UB : Nat) (Wdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_Mt1 : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 67 = Mt1) (h_UB : 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 2 = UB) (h_Wdt : 5 * u1 + 18 * dt + 16 * e3 + 1 * zp + 0 * u_z1 + 36 = Wdt) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) (h_dp : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = dp) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    let D1 := 4 * (b2 : Int) * tmS; let bq := ((b2 : Int) * dp + dmm * dmm - 68 * b2) * t - (68 * b2 * dm - 1156 * b2); 4913 * (UB : Int) * Wdt * D1 ≤ 48 * s * Mt1 * bq := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_hqt hp_B2_1_hqt chk_B2_1_hqt
  simp only [hn_B2_1_hqt, hp_B2_1_hqt, m_B2_1_Mt1, m_B2_1_UB, m_B2_1_Wdt, m_B2_1_b2, m_B2_1_dm, m_B2_1_dmm, m_B2_1_dp, m_B2_1_s, m_B2_1_t, m_B2_1_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 Mt1 12 55 19 3 0 67 h_Mt1, ev_m u1 dt e3 zp u_z1 UB 1 0 0 0 0 2 h_UB, ev_m u1 dt e3 zp u_z1 Wdt 5 18 16 1 0 36 h_Wdt, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm, ev_m u1 dt e3 zp u_z1 dp 3 86 43 5 0 106 h_dp, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind

theorem cert_B2_1_hat (u1 : Nat) (dt : Nat) (e3 : Nat) (zp : Nat) (u_z1 : Nat) (Mt1 : Nat) (UB : Nat) (Wdt : Nat) (b2 : Nat) (dm : Nat) (dmm : Nat) (dp : Nat) (s : Nat) (t : Nat) (tmS : Nat) (h_Mt1 : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 67 = Mt1) (h_UB : 1 * u1 + 0 * dt + 0 * e3 + 0 * zp + 0 * u_z1 + 2 = UB) (h_Wdt : 5 * u1 + 18 * dt + 16 * e3 + 1 * zp + 0 * u_z1 + 36 = Wdt) (h_b2 : 20 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = b2) (h_dm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 89 = dm) (h_dmm : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 72 = dmm) (h_dp : 3 * u1 + 86 * dt + 43 * e3 + 5 * zp + 0 * u_z1 + 106 = dp) (h_s : 12 * u1 + 55 * dt + 19 * e3 + 3 * zp + 0 * u_z1 + 84 = s) (h_t : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 56 = t) (h_tmS : 8 * u1 + 31 * dt + 24 * e3 + 2 * zp + 0 * u_z1 + 39 = tmS) :
    let D1 := 4 * (b2 : Int) * tmS; let ba := ((s : Int) * (b2 * dp + dmm * dmm) - 68 * b2 * dm) * t - (68 * s * b2 * dm - 1156 * b2 * dm); 4913 * (UB : Int) * Wdt * D1 ≤ 48 * Mt1 * ba := by
  have h := le5_sound u1 dt e3 zp u_z1 hn_B2_1_hat hp_B2_1_hat chk_B2_1_hat
  simp only [hn_B2_1_hat, hp_B2_1_hat, m_B2_1_Mt1, m_B2_1_UB, m_B2_1_Wdt, m_B2_1_b2, m_B2_1_dm, m_B2_1_dmm, m_B2_1_dp, m_B2_1_s, m_B2_1_t, m_B2_1_tmS, one5, ev5_c5, ev5_add, ev5_fsc5, ev_m u1 dt e3 zp u_z1 Mt1 12 55 19 3 0 67 h_Mt1, ev_m u1 dt e3 zp u_z1 UB 1 0 0 0 0 2 h_UB, ev_m u1 dt e3 zp u_z1 Wdt 5 18 16 1 0 36 h_Wdt, ev_m u1 dt e3 zp u_z1 b2 20 86 43 5 0 89 h_b2, ev_m u1 dt e3 zp u_z1 dm 3 86 43 5 0 89 h_dm, ev_m u1 dt e3 zp u_z1 dmm 3 86 43 5 0 72 h_dmm, ev_m u1 dt e3 zp u_z1 dp 3 86 43 5 0 106 h_dp, ev_m u1 dt e3 zp u_z1 s 12 55 19 3 0 84 h_s, ev_m u1 dt e3 zp u_z1 t 8 31 24 2 0 56 h_t, ev_m u1 dt e3 zp u_z1 tmS 8 31 24 2 0 39 h_tmS] at h
  have h_int := Int.ofNat_le.mpr h
  simp only [natCast_add_eq, natCast_mul_eq] at h_int
  grind


theorem int_unscale (c : Int) (hc : 0 < c) (a b : Int) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b + 1 ≤ a := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hlt (by omega : 0 ≤ c)
    have h1 : c * b + c ≤ c * a := by grind
    omega

theorem int_lt_unscale (c : Int) (hc : 0 < c) (a b : Int) (h : c * a < c * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ c)
    omega

theorem nat_pos_of_int_lt_17 (b : Nat) (h : (1 : Int) ≤ ((17 * b : Nat) : Int)) : 1 ≤ b := by
  rw [natCast_mul_eq] at h
  exact Nat.succ_le_of_lt (Int.ofNat_lt.mp (int_lt_unscale 17 (by decide) 0 b (by omega)))

theorem linear_pos_interp (A B jn jd t j : Int)
    (hjd : 0 < jd) (hlo : jn ≤ j * jd) (hhi : j ≤ t)
    (h1 : 1 ≤ A * jn - B * jd) (h2 : 1 ≤ A * t - B) :
    1 ≤ A * j - B := by
  let W : Int := j * jd - jn
  let V : Int := t * jd - j * jd
  have hW : 0 ≤ W := by dsimp only [W]; omega
  have hV : 0 ≤ V := by
    have hm := Int.mul_le_mul_of_nonneg_right hhi (by omega : 0 ≤ jd)
    dsimp only [V]; omega
  by_cases hW0 : W = 0
  · have hjd_val : jd * (A * j - B) = A * jn - B * jd := by dsimp only [W] at hW0; grind
    have h_lt := int_lt_unscale jd hjd 0 (A * j - B) (by omega)
    omega
  · by_cases hV0 : V = 0
    · have hj_t : j = t := by
        have h1e : jd * j ≤ jd * t := by dsimp only [V] at hV0; grind
        have h2e : jd * t ≤ jd * j := by dsimp only [V] at hV0; grind
        have hle := int_unscale jd hjd j t h1e
        have hge := int_unscale jd hjd t j h2e
        omega
      rw [hj_t]; exact h2
    · have hWpos : 0 < W := by omega
      have hVpos : 0 < V := by omega
      have hid : (W + V) * jd * (A * j - B) = V * (A * jn - B * jd) + W * (jd * (A * t - B)) := by
        dsimp only [W, V]; grind
      have ht1 : 0 < V * (A * jn - B * jd) := Int.mul_pos hVpos (by omega)
      have ht2 : 0 < W * (jd * (A * t - B)) := Int.mul_pos hWpos (Int.mul_pos hjd (by omega))
      have h_lt := int_lt_unscale ((W + V) * jd) (Int.mul_pos (by omega) hjd) 0 (A * j - B) (by omega)
      omega

theorem linear_nonneg_interp (A B jn jd t j : Int)
    (hjd : 0 < jd) (hlo : jn ≤ j * jd) (hhi : j ≤ t)
    (h1 : 0 ≤ A * jn - B * jd) (h2 : 0 ≤ A * t - B) :
    0 ≤ A * j - B := by
  let W : Int := j * jd - jn
  let V : Int := t * jd - j * jd
  have hW : 0 ≤ W := by dsimp only [W]; omega
  have hV : 0 ≤ V := by
    have hm := Int.mul_le_mul_of_nonneg_right hhi (by omega : 0 ≤ jd)
    dsimp only [V]; omega
  by_cases hWV : W + V = 0
  · have hW0 : W = 0 := by omega
    have hjd_val : jd * (A * j - B) = A * jn - B * jd := by dsimp only [W] at hW0; grind
    exact int_unscale jd hjd 0 (A * j - B) (by omega)
  · have hWVpos : 0 < W + V := by omega
    have hid : (W + V) * jd * (A * j - B) = V * (A * jn - B * jd) + W * (jd * (A * t - B)) := by
      dsimp only [W, V]; grind
    have ht1 : 0 ≤ V * (A * jn - B * jd) := Int.mul_nonneg hV h1
    have ht2 : 0 ≤ W * (jd * (A * t - B)) := Int.mul_nonneg hW (Int.mul_nonneg (by omega : 0 ≤ jd) h2)
    exact int_unscale ((W + V) * jd) (Int.mul_pos hWVpos hjd) 0 (A * j - B) (by omega)

theorem case3_lowS_bridge
    (D_tr S_tr B0_tr j t jn jd dc d0c sc1 s0c bc b0 w_den rden Zp W_num Mt1 U v dt3 s' α dt b_scale B_num : Int)
    (hjd : 0 < jd) (hlo : jn ≤ j * jd) (hhi : j ≤ t)
    (hj_pos : 0 < j) (hα_pos : 0 < α) (hs'_pos : 0 < s') (hU_pos : 0 < U) (hv_pos : 0 < v)
    (hwden_pos : 0 < w_den) (_hrden_pos : 0 < rden) (hMt1_pos : 1 ≤ Mt1) (hbsc_pos : 0 < b_scale)
    (hvdc_nn : 0 ≤ 6 * w_den * v * dc) (hW_nn : 0 ≤ W_num)
    (hD_eq : D_tr = j * (dc * j - d0c))
    (hS_eq : S_tr = s' * (sc1 * j - s0c))
    (hD_pos : 0 < D_tr) (hS_pos : 0 < S_tr)
    (hZp_le : Zp ≤ 2 * s') (hs'r : α * rden ≤ v * s')
    (hB_def : s' * j * B_num ≤ b_scale * B0_tr)
    (hB_eq : B_num = bc * j - b0) (hB_pos : 0 ≤ B_num)
    (hgt : 0 ≤ rden * (sc1 * t - s0c) * W_num - w_den * v * (6 * t * (dc * t - d0c) - 2 * Zp * (sc1 * t - s0c)))
    (hglo : 0 ≤ jd * rden * (sc1 * jn - s0c * jd) * W_num - w_den * v * (6 * jn * (dc * jn - d0c * jd) - 2 * jd * Zp * (sc1 * jn - s0c * jd)))
    (hht : 0 ≤ 12 * w_den * rden * Mt1 * (bc * t - b0) - b_scale * U * v * (W_num + 2 * w_den * dt3) * (dc * t - d0c))
    (hhlo : 0 ≤ 12 * w_den * rden * Mt1 * (bc * jn - b0 * jd) - b_scale * U * v * (W_num + 2 * w_den * dt3) * (dc * jn - d0c * jd))
    (hdt_lt : 2 * dt < dt3) :
    U * ((6 * D_tr - 4 * S_tr) * D_tr * α * α + 4 * D_tr * S_tr * α * dt) < 12 * S_tr * Mt1 * B0_tr := by
  let D1 : Int := dc * j - d0c
  let S1 : Int := sc1 * j - s0c
  have hD1_pos : 0 < D1 := by
    by_cases h0 : 0 < D1
    · exact h0
    · have : D1 ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (by omega : 0 ≤ j)
      rw [← hD_eq] at this; omega
  have hS1_pos : 0 < S1 := by
    by_cases h0 : 0 < S1
    · exact h0
    · have : S1 ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (by omega : 0 ≤ s')
      rw [← hS_eq] at this; omega
  -- 1) Concave interpolation on g(j):
  let c2 : Int := 6 * w_den * v * dc
  let c1 : Int := rden * sc1 * W_num + 6 * w_den * v * d0c + 2 * w_den * v * Zp * sc1
  let c0 : Int := rden * s0c * W_num + 2 * w_den * v * Zp * s0c
  have hgt' : 0 ≤ -(c2 * t * t) + c1 * t - c0 := by dsimp only [c2, c1, c0]; grind
  have hglo' : 0 ≤ -(c2 * jn * jn) + c1 * jn * jd - c0 * jd * jd := by dsimp only [c2, c1, c0]; grind
  have hgj := concave_interp_of_endpoints c2 c1 c0 hvdc_nn jn jd t j hjd hlo hhi hglo' hgt'
  have hg_ineq : w_den * v * (6 * j * D1 - 2 * Zp * S1) ≤ rden * S1 * W_num := by
    dsimp only [c2, c1, c0, D1, S1] at hgj; grind
  have hZp_mul : 2 * Zp * S1 ≤ 4 * s' * S1 := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hg_up : w_den * v * (6 * D_tr - 4 * S_tr) ≤ rden * S1 * W_num := by
    have h1 : 6 * D_tr - 4 * S_tr = 6 * j * D1 - 4 * s' * S1 := by rw [hD_eq, hS_eq]; grind
    have h2 : 6 * D_tr - 4 * S_tr ≤ 6 * j * D1 - 2 * Zp * S1 := by omega
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega : 0 ≤ w_den) (by omega : 0 ≤ v))
    omega
  have hg_alpha : w_den * v * ((6 * D_tr - 4 * S_tr) * α) ≤ v * s' * (S1 * W_num) := by
    have h1 : w_den * v * ((6 * D_tr - 4 * S_tr) * α) ≤ α * (rden * S1 * W_num) := by
      have hm := Int.mul_le_mul_of_nonneg_left hg_up (by omega : 0 ≤ α)
      have ha : α * (w_den * v * (6 * D_tr - 4 * S_tr)) = w_den * v * ((6 * D_tr - 4 * S_tr) * α) := by grind
      have hb : α * (rden * S1 * W_num) = α * (rden * (S1 * W_num)) := by grind
      omega
    have h2 : α * (rden * S1 * W_num) ≤ (v * s') * (S1 * W_num) := by
      have hm := Int.mul_le_mul_of_nonneg_right hs'r (Int.mul_nonneg (by omega : 0 ≤ S1) hW_nn)
      grind
    omega
  have hg_div_v : w_den * ((6 * D_tr - 4 * S_tr) * α) ≤ s' * S1 * W_num := by
    apply int_unscale v hv_pos
    have h1 : v * (w_den * ((6 * D_tr - 4 * S_tr) * α)) = w_den * v * ((6 * D_tr - 4 * S_tr) * α) := by grind
    have h2 : v * (s' * S1 * W_num) = v * s' * (S1 * W_num) := by grind
    omega
  have hdt_strict : w_den * (4 * S_tr * dt) < w_den * (2 * s' * S1 * dt3) := by
    have hpos : 0 < w_den * (2 * s' * S1) :=
      Int.mul_pos hwden_pos (Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 2) hs'_pos) hS1_pos)
    have hlt := Int.mul_lt_mul_of_pos_left hdt_lt hpos
    have he1 : w_den * (2 * s' * S1) * (2 * dt) = w_den * (4 * S_tr * dt) := by rw [hS_eq]; grind
    have he2 : w_den * (2 * s' * S1) * dt3 = w_den * (2 * s' * S1 * dt3) := by grind
    omega
  have hcomb1 : w_den * ((6 * D_tr - 4 * S_tr) * α + 4 * S_tr * dt) < s' * S1 * (W_num + 2 * w_den * dt3) := by
    have ha : w_den * ((6 * D_tr - 4 * S_tr) * α + 4 * S_tr * dt) =
        w_den * ((6 * D_tr - 4 * S_tr) * α) + w_den * (4 * S_tr * dt) := by grind
    have hb : s' * S1 * (W_num + 2 * w_den * dt3) = s' * S1 * W_num + w_den * (2 * s' * S1 * dt3) := by grind
    omega
  have hUDa_pos : 0 < U * D_tr * α := Int.mul_pos (Int.mul_pos hU_pos hD_pos) hα_pos
  have hstep1 : w_den * (U * ((6 * D_tr - 4 * S_tr) * D_tr * α * α + 4 * D_tr * S_tr * α * dt)) <
      S_tr * j * (U * α * (W_num + 2 * w_den * dt3) * D1) := by
    have hm := Int.mul_lt_mul_of_pos_left hcomb1 hUDa_pos
    have ha : U * D_tr * α * (w_den * ((6 * D_tr - 4 * S_tr) * α + 4 * S_tr * dt)) =
        w_den * (U * ((6 * D_tr - 4 * S_tr) * D_tr * α * α + 4 * D_tr * S_tr * α * dt)) := by grind
    have hb : U * D_tr * α * (s' * S1 * (W_num + 2 * w_den * dt3)) =
        S_tr * j * (U * α * (W_num + 2 * w_den * dt3) * D1) := by rw [hD_eq, hS_eq]; grind
    omega
  -- 2) Linear interpolation on h(j):
  let A_h : Int := 12 * w_den * rden * Mt1 * bc - b_scale * U * v * (W_num + 2 * w_den * dt3) * dc
  let B_h : Int := b_scale * U * v * (W_num + 2 * w_den * dt3) * d0c - 12 * w_den * rden * Mt1 * b0
  have hhj := linear_nonneg_interp A_h (-B_h) jn jd t j hjd hlo hhi
    (by dsimp only [A_h, B_h]; grind) (by dsimp only [A_h, B_h]; grind)
  have hh_ineq : b_scale * U * v * (W_num + 2 * w_den * dt3) * D1 ≤ 12 * w_den * rden * Mt1 * B_num := by
    dsimp only [A_h, B_h, D1] at hhj; rw [hB_eq]; grind
  have hh_alpha : b_scale * U * v * α * (W_num + 2 * w_den * dt3) * D1 ≤ 12 * w_den * (v * s') * Mt1 * B_num := by
    have h1 : b_scale * U * v * α * (W_num + 2 * w_den * dt3) * D1 ≤ α * (12 * w_den * rden * Mt1 * B_num) := by
      have hm := Int.mul_le_mul_of_nonneg_left hh_ineq (by omega : 0 ≤ α)
      have ha : α * (b_scale * U * v * (W_num + 2 * w_den * dt3) * D1) =
          b_scale * U * v * α * (W_num + 2 * w_den * dt3) * D1 := by grind
      omega
    have h2 : α * (12 * w_den * rden * Mt1 * B_num) ≤ (v * s') * (12 * w_den * Mt1 * B_num) := by
      have hcoef : 0 ≤ 12 * w_den * Mt1 * B_num :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) hB_pos
      have hm := Int.mul_le_mul_of_nonneg_right hs'r hcoef
      grind
    have he : (v * s') * (12 * w_den * Mt1 * B_num) = 12 * w_den * (v * s') * Mt1 * B_num := by grind
    omega
  have hh_div_v : b_scale * U * α * (W_num + 2 * w_den * dt3) * D1 ≤ 12 * w_den * s' * Mt1 * B_num := by
    apply int_unscale v hv_pos
    have h1 : v * (b_scale * U * α * (W_num + 2 * w_den * dt3) * D1) = b_scale * U * v * α * (W_num + 2 * w_den * dt3) * D1 := by grind
    have h2 : v * (12 * w_den * s' * Mt1 * B_num) = 12 * w_den * (v * s') * Mt1 * B_num := by grind
    omega
  have hSj_pos : 0 ≤ S_tr * j := Int.mul_nonneg (by omega) (by omega)
  have hh_mul : b_scale * (S_tr * j * (U * α * (W_num + 2 * w_den * dt3) * D1)) ≤
      b_scale * (12 * w_den * S_tr * Mt1 * B0_tr) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hh_div_v hSj_pos
    have h2 : S_tr * j * (12 * w_den * s' * Mt1 * B_num) = (12 * w_den * S_tr * Mt1) * (s' * j * B_num) := by grind
    have h3 : (12 * w_den * S_tr * Mt1) * (s' * j * B_num) ≤ (12 * w_den * S_tr * Mt1) * (b_scale * B0_tr) := by
      have hcoef : 0 ≤ 12 * w_den * S_tr * Mt1 :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      exact Int.mul_le_mul_of_nonneg_left hB_def hcoef
    have ha : S_tr * j * (b_scale * U * α * (W_num + 2 * w_den * dt3) * D1) =
        b_scale * (S_tr * j * (U * α * (W_num + 2 * w_den * dt3) * D1)) := by grind
    have hb : (12 * w_den * S_tr * Mt1) * (b_scale * B0_tr) = b_scale * (12 * w_den * S_tr * Mt1 * B0_tr) := by grind
    omega
  have hh_div_b : S_tr * j * (U * α * (W_num + 2 * w_den * dt3) * D1) ≤ 12 * w_den * S_tr * Mt1 * B0_tr :=
    int_unscale b_scale hbsc_pos _ _ hh_mul
  have hfinal_mul : w_den * (U * ((6 * D_tr - 4 * S_tr) * D_tr * α * α + 4 * D_tr * S_tr * α * dt)) <
      w_den * (12 * S_tr * Mt1 * B0_tr) := by
    have he : 12 * w_den * S_tr * Mt1 * B0_tr = w_den * (12 * S_tr * Mt1 * B0_tr) := by grind
    omega
  exact int_lt_unscale w_den hwden_pos _ _ hfinal_mul

theorem case3_highS_of_h
    (D_tr S_tr B0_tr j t jn jd dc d0c bc b0 w_den rden W_num Mt1 U v dt3 s' α dt b_scale B_num : Int)
    (hjd : 0 < jd) (hlo : jn ≤ j * jd) (hhi : j ≤ t)
    (hj_pos : 0 < j) (hα_pos : 0 < α) (hs'_pos : 0 < s') (hU_pos : 0 < U) (hv_pos : 0 < v)
    (hwden_pos : 0 < w_den) (hMt1_pos : 1 ≤ Mt1) (hbsc_pos : 0 < b_scale) (hW_nn : 0 ≤ W_num)
    (hD_eq : D_tr = j * (dc * j - d0c))
    (hD_pos : 0 < D_tr) (hS_pos : 0 < S_tr) (hB_pos : 0 ≤ B_num)
    (hhighS : 3 * D_tr ≤ 2 * S_tr)
    (hs'r : α * rden ≤ v * s')
    (hB_def : s' * j * B_num ≤ b_scale * B0_tr)
    (hB_eq : B_num = bc * j - b0)
    (hht : 0 ≤ 12 * w_den * rden * Mt1 * (bc * t - b0) - b_scale * U * v * (W_num + 2 * w_den * dt3) * (dc * t - d0c))
    (hhlo : 0 ≤ 12 * w_den * rden * Mt1 * (bc * jn - b0 * jd) - b_scale * U * v * (W_num + 2 * w_den * dt3) * (dc * jn - d0c * jd))
    (hdt_lt : 2 * dt < dt3) :
    U * D_tr * D_tr * dt * α < 2 * S_tr * Mt1 * B0_tr := by
  let D1 : Int := dc * j - d0c
  have hD1_pos : 0 < D1 := by
    by_cases h0 : 0 < D1
    · exact h0
    · have : D1 ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (by omega : 0 ≤ j)
      rw [← hD_eq] at this; omega
  let A_h : Int := 12 * w_den * rden * Mt1 * bc - b_scale * U * v * (W_num + 2 * w_den * dt3) * dc
  let B_h : Int := b_scale * U * v * (W_num + 2 * w_den * dt3) * d0c - 12 * w_den * rden * Mt1 * b0
  have hhj := linear_nonneg_interp A_h (-B_h) jn jd t j hjd hlo hhi
    (by dsimp only [A_h, B_h]; grind) (by dsimp only [A_h, B_h]; grind)
  have hh_ineq : b_scale * U * v * (W_num + 2 * w_den * dt3) * D1 ≤ 12 * w_den * rden * Mt1 * B_num := by
    dsimp only [A_h, B_h, D1] at hhj; rw [hB_eq]; grind
  have hdt_w_lt : 4 * w_den * dt < W_num + 2 * w_den * dt3 := by
    have h1 := Int.mul_lt_mul_of_pos_left hdt_lt (by omega : 0 < 2 * w_den)
    grind
  have hbUvD_pos : 0 < b_scale * U * v * D1 :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hbsc_pos hU_pos) hv_pos) hD1_pos
  have hstrict_4 : (4 * w_den) * (b_scale * U * v * dt * D1) < (4 * w_den) * (3 * rden * Mt1 * B_num) := by
    have h1 := Int.mul_lt_mul_of_pos_left hdt_w_lt hbUvD_pos
    have ha : (b_scale * U * v * D1) * (4 * w_den * dt) = (4 * w_den) * (b_scale * U * v * dt * D1) := by grind
    have hb : (b_scale * U * v * D1) * (W_num + 2 * w_den * dt3) = b_scale * U * v * (W_num + 2 * w_den * dt3) * D1 := by grind
    have hc : 12 * w_den * rden * Mt1 * B_num = (4 * w_den) * (3 * rden * Mt1 * B_num) := by grind
    omega
  have hs_ineq : b_scale * U * v * dt * D1 < 3 * rden * Mt1 * B_num :=
    int_lt_unscale (4 * w_den) (by omega) _ _ hstrict_4
  have haD_pos : 0 < α * D_tr := Int.mul_pos hα_pos hD_pos
  have hmul_a : b_scale * U * v * α * dt * D_tr * D1 < 3 * (α * rden) * Mt1 * B_num * D_tr := by
    have hm := Int.mul_lt_mul_of_pos_left hs_ineq haD_pos
    have hl : α * D_tr * (b_scale * U * v * dt * D1) = b_scale * U * v * α * dt * D_tr * D1 := by grind
    have hr : α * D_tr * (3 * rden * Mt1 * B_num) = 3 * (α * rden) * Mt1 * B_num * D_tr := by grind
    omega
  have hmul_s' : 3 * (α * rden) * Mt1 * B_num * D_tr ≤ 3 * (v * s') * Mt1 * B_num * D_tr := by
    have hcoef : 0 ≤ 3 * Mt1 * B_num * D_tr :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hB_pos) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right hs'r hcoef
    grind
  have hdiv_v : b_scale * U * α * dt * D_tr * D1 < 3 * s' * Mt1 * B_num * D_tr := by
    apply int_lt_unscale v hv_pos
    have hl : v * (b_scale * U * α * dt * D_tr * D1) = b_scale * U * v * α * dt * D_tr * D1 := by grind
    have hr : v * (3 * s' * Mt1 * B_num * D_tr) = 3 * (v * s') * Mt1 * B_num * D_tr := by grind
    omega
  have hmul_j : b_scale * (U * D_tr * D_tr * dt * α) < b_scale * (2 * S_tr * Mt1 * B0_tr) := by
    have hm := Int.mul_lt_mul_of_pos_left hdiv_v hj_pos
    have hl : j * (b_scale * U * α * dt * D_tr * D1) = b_scale * (U * D_tr * D_tr * dt * α) := by
      rw [hD_eq]; grind
    have hr1 : j * (3 * s' * Mt1 * B_num * D_tr) = (3 * D_tr) * Mt1 * (s' * j * B_num) := by grind
    have hr2 : (3 * D_tr) * Mt1 * (s' * j * B_num) ≤ (2 * S_tr) * Mt1 * (s' * j * B_num) := by
      have hcoef : 0 ≤ Mt1 * (s' * j * B_num) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hB_pos)
      have h1 := Int.mul_le_mul_of_nonneg_right hhighS hcoef
      grind
    have hr3 : (2 * S_tr) * Mt1 * (s' * j * B_num) ≤ (2 * S_tr) * Mt1 * (b_scale * B0_tr) := by
      have hcoef : 0 ≤ 2 * S_tr * Mt1 := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have h1 := Int.mul_le_mul_of_nonneg_left hB_def hcoef
      grind
    have hr4 : (2 * S_tr) * Mt1 * (b_scale * B0_tr) = b_scale * (2 * S_tr * Mt1 * B0_tr) := by grind
    omega
  exact int_lt_unscale b_scale hbsc_pos _ _ hmul_j

theorem mul_17_cube_lt (a b c d e : Nat)
    (h : 17 * ((17 * a : Nat) : Int) * ((17 * b : Nat) : Int) <
      ((17 * c : Nat) : Int) * ((17 * d : Nat) : Int) * ((17 * e : Nat) : Int)) :
    a * b < c * d * e := by
  have h1 : (4913 : Int) * ((a * b : Nat) : Int) < 4913 * ((c * d * e : Nat) : Int) := by
    simp only [natCast_mul_eq] at h ⊢; grind
  have h2 := int_lt_unscale 4913 (by decide) ((a * b : Nat) : Int) ((c * d * e : Nat) : Int) h1
  exact Int.ofNat_lt.mp h2

theorem nat_mul_lt_of_le (s w M t M0 s' j : Nat)
    (_hs : 0 < s) (h1 : s * w < M * t * M0) (h2 : M0 ≤ s') (h3 : t * s' ≤ s * j) :
    w < M * j := by
  have hm1 : M * t * M0 ≤ M * t * s' := Nat.mul_le_mul_left (M * t) h2
  have hm2 : M * t * s' ≤ M * (s * j) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left M h3
  have hm3 : M * (s * j) = s * (M * j) := Nat.mul_left_comm M s j
  have hlt : s * w < s * (M * j) := Nat.lt_of_lt_of_le h1 (Nat.le_trans hm1 (hm3 ▸ hm2))
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem int_D_w_cast (D w j : Nat) (hj : 1 ≤ j) (hD : D = w * j * (j - 1)) :
    (D : Int) = (j : Int) * ((w : Int) * j - w) := by
  rw [hD, Nat.mul_assoc, natCast_mul_eq, natCast_mul_eq, Int.ofNat_sub hj]; grind

theorem int_D_b2_cast (D b2 j : Nat) (hj : 1 ≤ j) (hD : D = 4 * b2 * j * (j - 1)) :
    (D : Int) = (j : Int) * (4 * (b2 : Int) * j - 4 * b2) := by
  rw [hD, Nat.mul_assoc (4 * b2) j (j - 1), natCast_mul_eq, natCast_mul_eq, natCast_mul_eq, Int.ofNat_sub hj]; grind

theorem int_D_le_St (D S_num t D1 S1 s : Int)
    (ht : 0 ≤ t) (hD : D = t * D1) (hS : S_num = s * S1) (htail : D1 ≤ s * S1) :
    D ≤ S_num * t := by
  rw [hD, hS]
  have h1 := Int.mul_le_mul_of_nonneg_left htail ht
  grind

theorem int_scale_h_le (s c Mt1 b UB v Wc D1 : Int)
    (hs : 0 ≤ s) (h : 0 ≤ c * Mt1 * b - UB * v * Wc * D1) :
    0 ≤ c * s * Mt1 * b - s * UB * v * Wc * D1 := by
  have h1 := Int.mul_le_mul_of_nonneg_left h hs
  grind

theorem int_scale_h_le1 (s c Mt1 b Wc D1 : Int)
    (hs : 0 ≤ s) (h : 0 ≤ c * Mt1 * b - Wc * D1) :
    0 ≤ c * s * Mt1 * b - s * 1 * 1 * Wc * D1 := by
  have h1 := Int.mul_le_mul_of_nonneg_left h hs
  grind

theorem lin_b2_of_M (L ck M b2 eps : Nat) (hL : L + ck = 17 * M) (hb : b2 + eps = M) (hle : 17 * eps ≤ ck) :
    L + (ck - 17 * eps) = 17 * b2 := by
  omega

theorem lin_dp_of_dm (L ck dm dp eps : Nat) (hL : L + ck = 17 * dm) (hdp : dp = dm + eps) :
    L + (ck + 17 * eps) = 17 * dp := by
  omega

theorem lin_dmm_of_dm (L ck dm dmm eps : Nat) (hL : L + ck = 17 * dm) (hdmm : dmm + eps = dm) (hle : 17 * eps ≤ ck) :
    L + (ck - 17 * eps) = 17 * dmm := by
  omega

theorem sh_5_0 (c0 c1 c2 c3 c4 R0 R1 v0 a k v1 v2 v3 v4 T : Nat)
    (hk : R0 + c0 * k = R1) (hv : v0 = a + k)
    (h : c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3 + c4 * v4 + R0 = T) :
    c0 * a + c1 * v1 + c2 * v2 + c3 * v3 + c4 * v4 + R1 = T := by
  subst hk hv; grind

theorem sh_5_1 (c0 c1 c2 c3 c4 R0 R1 v0 v1 a k v2 v3 v4 T : Nat)
    (hk : R0 + c1 * k = R1) (hv : v1 = a + k)
    (h : c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3 + c4 * v4 + R0 = T) :
    c0 * v0 + c1 * a + c2 * v2 + c3 * v3 + c4 * v4 + R1 = T := by
  subst hk hv; grind

theorem sh_5_2 (c0 c1 c2 c3 c4 R0 R1 v0 v1 v2 a k v3 v4 T : Nat)
    (hk : R0 + c2 * k = R1) (hv : v2 = a + k)
    (h : c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3 + c4 * v4 + R0 = T) :
    c0 * v0 + c1 * v1 + c2 * a + c3 * v3 + c4 * v4 + R1 = T := by
  subst hk hv; grind

theorem sh_5_3 (c0 c1 c2 c3 c4 R0 R1 v0 v1 v2 v3 a k v4 T : Nat)
    (hk : R0 + c3 * k = R1) (hv : v3 = a + k)
    (h : c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3 + c4 * v4 + R0 = T) :
    c0 * v0 + c1 * v1 + c2 * v2 + c3 * a + c4 * v4 + R1 = T := by
  subst hk hv; grind

theorem sh_5_4 (c0 c1 c2 c3 c4 R0 R1 v0 v1 v2 v3 v4 a k T : Nat)
    (hk : R0 + c4 * k = R1) (hv : v4 = a + k)
    (h : c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3 + c4 * v4 + R0 = T) :
    c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3 + c4 * a + R1 = T := by
  subst hk hv; grind

theorem reparam_C1 (x0 u a b : Nat) (h : u ≤ x0) (ha : a = x0 - u) (hb : b = u) :
    x0 = 1 * a + 1 * b ∧ u = 0 * a + 1 * b + 0 := by omega

theorem reparam_C2 (x0 u a b : Nat) (h1 : ¬ u ≤ x0) (h2 : u ≤ 2 * x0 + 1)
    (ha : a = 2 * x0 + 1 - u) (hb : b = u - x0 - 1) :
    x0 = 1 * a + 1 * b ∧ u = 1 * a + 2 * b + 1 := by omega

theorem reparam_C3a (x0 u a b : Nat) (h1 : ¬ u ≤ 2 * x0 + 1) (h2 : u ≤ 3 * x0 + 2)
    (ha : a = 3 * x0 + 2 - u) (hb : b = u - 2 * x0 - 2) :
    x0 = 1 * a + 1 * b ∧ u = 2 * a + 3 * b + 2 := by omega

theorem reparam_C3b (x0 u a b : Nat) (h1 : ¬ u ≤ 3 * x0 + 2)
    (ha : a = x0) (hb : b = u - 3 * x0 - 3) :
    x0 = 1 * a + 0 * b ∧ u = 3 * a + 1 * b + 3 := by omega

theorem subcone_lin_5 (k0 k1 k2 k3 k4 kk m0 m1 mk n0 n1 o0 o1 rr x0 u a b dt e3 zp T : Nat)
    (hx0 : x0 = n0 * a + n1 * b) (hu : u = o0 * a + o1 * b + rr)
    (hc0 : k0 * n0 + k1 * o0 = m0) (hc1 : k0 * n1 + k1 * o1 = m1) (hck : kk + k1 * rr = mk)
    (h : k0 * x0 + k1 * u + k2 * dt + k3 * e3 + k4 * zp + kk = T) :
    m0 * a + m1 * b + k2 * dt + k3 * e3 + k4 * zp + mk = T := by
  subst hc0 hc1 hck; rw [hx0, hu] at h; grind

theorem mk_WR_x0 (c0 cu cdt ce cz ck x0 u dt e3 zp v WR : Nat)
    (hv : v = x0 + 2) (h : WR = c0 * v + cu * u + cdt * dt + ce * e3 + cz * zp + ck) :
    c0 * x0 + cu * u + cdt * dt + ce * e3 + cz * zp + (ck + 2 * c0) = WR := by
  subst hv h; grind

theorem mk_WRdt_x0 (c0 cu cdt ce cz ck x0 u dt e3 zp WR WRdt dt3 : Nat)
    (hWR : c0 * x0 + cu * u + cdt * dt + ce * e3 + cz * zp + ck = WR)
    (hWdt : WRdt = WR + 8 * dt3) (hdt3 : dt3 = 2 * dt + 3) :
    c0 * x0 + cu * u + (cdt + 16) * dt + ce * e3 + cz * zp + (ck + 24) = WRdt := by
  subst hWdt hdt3 hWR; grind

theorem regimeA_sh4_zp (_k d0 x1 dt e3 zp : Nat)
    (_h17k : 17 * _k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36)
    (hd0 : ¬ 1 ≤ d0) (hx1 : ¬ 2 ≤ x1) (hdt : ¬ 1 ≤ dt) (he3 : ¬ 1 ≤ e3) : 3 ≤ zp := by
  rcases (by omega : x1 = 0 ∨ x1 = 1) with rfl | rfl <;> omega

theorem regimeA_v1_sh3_zp (_k d0 dt e3 zp : Nat)
    (_h17k : 17 * _k = 8 * d0 + 24 * dt + 12 * e3 + zp + 24)
    (hd0 : ¬ 1 ≤ d0) (hdt : ¬ 1 ≤ dt) (he3 : ¬ 1 ≤ e3) : 1 ≤ zp := by
  omega


theorem case3_43_4_regimeA_v1_lin
    (k p dt e3 t s ℓ M w dm d0 zp Mt Mt1 M0 r1 tmS17 W Wdt dt3 : Nat)
    (_hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hℓM : ℓ = M + d0 + 2) (_htM : t < M)
    (hzp : 4 * p = 43 * k + zp)
    (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1) (hM0 : M0 = Mt1 + d0) (hr1 : r1 = d0 + 1)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hW : W = 4 * e3 + zp + 3) (hdt3 : dt3 = 2 * dt + 3) (hWdt : Wdt = W + 4 * dt3) :
    17 * k = 8 * d0 + 24 * dt + 12 * e3 + zp + 24 ∧ 23 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * 0 + 86 = 17 * M ∧ 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 55 = 17 * M0 ∧ 7 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 38 = 17 * Mt ∧ 7 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 55 = 17 * Mt1 ∧ 0 * d0 + 0 * dt + 4 * e3 + 1 * zp + 0 * 0 + 3 = W ∧ 0 * d0 + 8 * dt + 4 * e3 + 1 * zp + 0 * 0 + 15 = Wdt ∧ 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * 0 + 86 = 17 * dm ∧ 1 * d0 + 0 * dt + 0 * e3 + 0 * zp + 0 * 0 + 1 = r1 ∧ 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 72 = 17 * s ∧ 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * 0 + 48 = 17 * t ∧ 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * 0 + 31 = tmS17 ∧ 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * 0 + 172 = 17 * w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem case3_43_4_regimeA_v1_sh_certs
    (_k d0 dt e3 zp t s M w dm Mt1 M0 tmS17 W Wdt dt3 : Nat)
    (_h17k : 17 * _k = 8 * d0 + 24 * dt + 12 * e3 + zp + 24)
    (_h_Av1_t : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * 0 + 48 = 17 * t)
    (h_Av1_s : 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 72 = 17 * s)
    (_h_Av1_M : 23 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * 0 + 86 = 17 * M)
    (h_Av1_dm : 40 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * 0 + 86 = 17 * dm)
    (h_Av1_w : 63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * 0 + 172 = 17 * w)
    (h_Av1_Mt1 : 7 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 55 = 17 * Mt1)
    (h_Av1_M0 : 24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 55 = 17 * M0)
    (h_Av1_tmS : 16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * 0 + 31 = tmS17)
    (_h_Av1_W : 0 * d0 + 0 * dt + 4 * e3 + 1 * zp + 0 * 0 + 3 = W)
    (h_Av1_Wdt : 0 * d0 + 8 * dt + 4 * e3 + 1 * zp + 0 * 0 + 15 = Wdt)
    (h_Av1_d0u : 1 * d0 + 0 * dt + 0 * e3 + 0 * zp + 0 * 0 + 0 = d0)
    (htmS17 : 17 * (t - 1) = tmS17) (hWdt : Wdt = W + 4 * dt3) (ht2 : 2 ≤ t) :
    ((1 : Int) ≤ ((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) ∧
    (0 ≤ 24 * (Mt1 : Int) * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) -
      (W + 4 * dt3) * ((w : Int) * t - w)) := by
  have h_Av1_t := _h_Av1_t
  by_cases hsd0 : 1 ≤ d0
  · let d0s := d0 - 1
    have hs_sh0 : d0 = d0s + 1 := (Nat.sub_add_cancel hsd0).symm
    have hc1 := cert_Av1_sh0_bat d0s dt e3 zp 0 (17 * M0) d0 (17 * dm) (17 * s) (17 * t) (17 * w) (sh_5_0 24 55 19 3 0 55 79 d0 d0s 1 dt e3 zp 0 (17 * M0) (by decide) hs_sh0 h_Av1_M0) (sh_5_0 1 0 0 0 0 0 1 d0 d0s 1 dt e3 zp 0 d0 (by decide) hs_sh0 h_Av1_d0u) (sh_5_0 40 86 43 5 0 86 126 d0 d0s 1 dt e3 zp 0 (17 * dm) (by decide) hs_sh0 h_Av1_dm) (sh_5_0 24 55 19 3 0 72 96 d0 d0s 1 dt e3 zp 0 (17 * s) (by decide) hs_sh0 h_Av1_s) (sh_5_0 16 31 24 2 0 48 64 d0 d0s 1 dt e3 zp 0 (17 * t) (by decide) hs_sh0 h_Av1_t) (sh_5_0 63 172 86 10 0 172 235 d0 d0s 1 dt e3 zp 0 (17 * w) (by decide) hs_sh0 h_Av1_w)
    have hc2 := cert_Av1_sh0_hat d0s dt e3 zp 0 (17 * M0) (17 * Mt1) Wdt d0 (17 * dm) (17 * s) (17 * t) tmS17 (17 * w) (sh_5_0 24 55 19 3 0 55 79 d0 d0s 1 dt e3 zp 0 (17 * M0) (by decide) hs_sh0 h_Av1_M0) (sh_5_0 7 55 19 3 0 55 62 d0 d0s 1 dt e3 zp 0 (17 * Mt1) (by decide) hs_sh0 h_Av1_Mt1) (sh_5_0 0 8 4 1 0 15 15 d0 d0s 1 dt e3 zp 0 Wdt (by decide) hs_sh0 h_Av1_Wdt) (sh_5_0 1 0 0 0 0 0 1 d0 d0s 1 dt e3 zp 0 d0 (by decide) hs_sh0 h_Av1_d0u) (sh_5_0 40 86 43 5 0 86 126 d0 d0s 1 dt e3 zp 0 (17 * dm) (by decide) hs_sh0 h_Av1_dm) (sh_5_0 24 55 19 3 0 72 96 d0 d0s 1 dt e3 zp 0 (17 * s) (by decide) hs_sh0 h_Av1_s) (sh_5_0 16 31 24 2 0 48 64 d0 d0s 1 dt e3 zp 0 (17 * t) (by decide) hs_sh0 h_Av1_t) (sh_5_0 16 31 24 2 0 31 47 d0 d0s 1 dt e3 zp 0 tmS17 (by decide) hs_sh0 h_Av1_tmS) (sh_5_0 63 172 86 10 0 172 235 d0 d0s 1 dt e3 zp 0 (17 * w) (by decide) hs_sh0 h_Av1_w)
    refine ⟨?_, ?_⟩
    · have h1 : (0 : Int) < 83521 * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) := by
        simp only [natCast_mul_eq] at hc1 ⊢; grind
      exact int_lt_unscale 83521 (by decide) 0 _ h1
    · rw [← htmS17, hWdt] at hc2
      have h1 : (1419857 : Int) * 0 ≤ 1419857 * (24 * (Mt1 : Int) * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t -
          (s * dm * w - (dm + M0 * d0) * w)) - (W + 4 * dt3) * ((w : Int) * t - w)) := by
        simp only [natCast_add_eq, natCast_mul_eq] at hc2 ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc2; grind
      exact int_unscale 1419857 (by decide) 0 _ h1
  · by_cases hsdt : 1 ≤ dt
    · let dts := dt - 1
      have hs_sh1 : dt = dts + 1 := (Nat.sub_add_cancel hsdt).symm
      have hc1 := cert_Av1_sh1_bat d0 dts e3 zp 0 (17 * M0) d0 (17 * dm) (17 * s) (17 * t) (17 * w) (sh_5_1 24 55 19 3 0 55 110 d0 dt dts 1 e3 zp 0 (17 * M0) (by decide) hs_sh1 h_Av1_M0) (sh_5_1 1 0 0 0 0 0 0 d0 dt dts 1 e3 zp 0 d0 (by decide) hs_sh1 h_Av1_d0u) (sh_5_1 40 86 43 5 0 86 172 d0 dt dts 1 e3 zp 0 (17 * dm) (by decide) hs_sh1 h_Av1_dm) (sh_5_1 24 55 19 3 0 72 127 d0 dt dts 1 e3 zp 0 (17 * s) (by decide) hs_sh1 h_Av1_s) (sh_5_1 16 31 24 2 0 48 79 d0 dt dts 1 e3 zp 0 (17 * t) (by decide) hs_sh1 h_Av1_t) (sh_5_1 63 172 86 10 0 172 344 d0 dt dts 1 e3 zp 0 (17 * w) (by decide) hs_sh1 h_Av1_w)
      have hc2 := cert_Av1_sh1_hat d0 dts e3 zp 0 (17 * M0) (17 * Mt1) Wdt d0 (17 * dm) (17 * s) (17 * t) tmS17 (17 * w) (sh_5_1 24 55 19 3 0 55 110 d0 dt dts 1 e3 zp 0 (17 * M0) (by decide) hs_sh1 h_Av1_M0) (sh_5_1 7 55 19 3 0 55 110 d0 dt dts 1 e3 zp 0 (17 * Mt1) (by decide) hs_sh1 h_Av1_Mt1) (sh_5_1 0 8 4 1 0 15 23 d0 dt dts 1 e3 zp 0 Wdt (by decide) hs_sh1 h_Av1_Wdt) (sh_5_1 1 0 0 0 0 0 0 d0 dt dts 1 e3 zp 0 d0 (by decide) hs_sh1 h_Av1_d0u) (sh_5_1 40 86 43 5 0 86 172 d0 dt dts 1 e3 zp 0 (17 * dm) (by decide) hs_sh1 h_Av1_dm) (sh_5_1 24 55 19 3 0 72 127 d0 dt dts 1 e3 zp 0 (17 * s) (by decide) hs_sh1 h_Av1_s) (sh_5_1 16 31 24 2 0 48 79 d0 dt dts 1 e3 zp 0 (17 * t) (by decide) hs_sh1 h_Av1_t) (sh_5_1 16 31 24 2 0 31 62 d0 dt dts 1 e3 zp 0 tmS17 (by decide) hs_sh1 h_Av1_tmS) (sh_5_1 63 172 86 10 0 172 344 d0 dt dts 1 e3 zp 0 (17 * w) (by decide) hs_sh1 h_Av1_w)
      refine ⟨?_, ?_⟩
      · have h1 : (0 : Int) < 83521 * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) := by
          simp only [natCast_mul_eq] at hc1 ⊢; grind
        exact int_lt_unscale 83521 (by decide) 0 _ h1
      · rw [← htmS17, hWdt] at hc2
        have h1 : (1419857 : Int) * 0 ≤ 1419857 * (24 * (Mt1 : Int) * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t -
            (s * dm * w - (dm + M0 * d0) * w)) - (W + 4 * dt3) * ((w : Int) * t - w)) := by
          simp only [natCast_add_eq, natCast_mul_eq] at hc2 ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc2; grind
        exact int_unscale 1419857 (by decide) 0 _ h1
    · by_cases hse3 : 1 ≤ e3
      · let e3s := e3 - 1
        have hs_sh2 : e3 = e3s + 1 := (Nat.sub_add_cancel hse3).symm
        have hc1 := cert_Av1_sh2_bat d0 dt e3s zp 0 (17 * M0) d0 (17 * dm) (17 * s) (17 * t) (17 * w) (sh_5_2 24 55 19 3 0 55 74 d0 dt e3 e3s 1 zp 0 (17 * M0) (by decide) hs_sh2 h_Av1_M0) (sh_5_2 1 0 0 0 0 0 0 d0 dt e3 e3s 1 zp 0 d0 (by decide) hs_sh2 h_Av1_d0u) (sh_5_2 40 86 43 5 0 86 129 d0 dt e3 e3s 1 zp 0 (17 * dm) (by decide) hs_sh2 h_Av1_dm) (sh_5_2 24 55 19 3 0 72 91 d0 dt e3 e3s 1 zp 0 (17 * s) (by decide) hs_sh2 h_Av1_s) (sh_5_2 16 31 24 2 0 48 72 d0 dt e3 e3s 1 zp 0 (17 * t) (by decide) hs_sh2 h_Av1_t) (sh_5_2 63 172 86 10 0 172 258 d0 dt e3 e3s 1 zp 0 (17 * w) (by decide) hs_sh2 h_Av1_w)
        have hc2 := cert_Av1_sh2_hat d0 dt e3s zp 0 (17 * M0) (17 * Mt1) Wdt d0 (17 * dm) (17 * s) (17 * t) tmS17 (17 * w) (sh_5_2 24 55 19 3 0 55 74 d0 dt e3 e3s 1 zp 0 (17 * M0) (by decide) hs_sh2 h_Av1_M0) (sh_5_2 7 55 19 3 0 55 74 d0 dt e3 e3s 1 zp 0 (17 * Mt1) (by decide) hs_sh2 h_Av1_Mt1) (sh_5_2 0 8 4 1 0 15 19 d0 dt e3 e3s 1 zp 0 Wdt (by decide) hs_sh2 h_Av1_Wdt) (sh_5_2 1 0 0 0 0 0 0 d0 dt e3 e3s 1 zp 0 d0 (by decide) hs_sh2 h_Av1_d0u) (sh_5_2 40 86 43 5 0 86 129 d0 dt e3 e3s 1 zp 0 (17 * dm) (by decide) hs_sh2 h_Av1_dm) (sh_5_2 24 55 19 3 0 72 91 d0 dt e3 e3s 1 zp 0 (17 * s) (by decide) hs_sh2 h_Av1_s) (sh_5_2 16 31 24 2 0 48 72 d0 dt e3 e3s 1 zp 0 (17 * t) (by decide) hs_sh2 h_Av1_t) (sh_5_2 16 31 24 2 0 31 55 d0 dt e3 e3s 1 zp 0 tmS17 (by decide) hs_sh2 h_Av1_tmS) (sh_5_2 63 172 86 10 0 172 258 d0 dt e3 e3s 1 zp 0 (17 * w) (by decide) hs_sh2 h_Av1_w)
        refine ⟨?_, ?_⟩
        · have h1 : (0 : Int) < 83521 * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) := by
            simp only [natCast_mul_eq] at hc1 ⊢; grind
          exact int_lt_unscale 83521 (by decide) 0 _ h1
        · rw [← htmS17, hWdt] at hc2
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * (24 * (Mt1 : Int) * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t -
              (s * dm * w - (dm + M0 * d0) * w)) - (W + 4 * dt3) * ((w : Int) * t - w)) := by
            simp only [natCast_add_eq, natCast_mul_eq] at hc2 ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc2; grind
          exact int_unscale 1419857 (by decide) 0 _ h1
      · have hszp : 1 ≤ zp := regimeA_v1_sh3_zp _k d0 dt e3 zp _h17k hsd0 hsdt hse3
        let zps := zp - 1
        have hs_sh3 : zp = zps + 1 := (Nat.sub_add_cancel hszp).symm
        have hc1 := cert_Av1_sh3_bat d0 dt e3 zps 0 (17 * M0) d0 (17 * dm) (17 * s) (17 * t) (17 * w) (sh_5_3 24 55 19 3 0 55 58 d0 dt e3 zp zps 1 0 (17 * M0) (by decide) hs_sh3 h_Av1_M0) (sh_5_3 1 0 0 0 0 0 0 d0 dt e3 zp zps 1 0 d0 (by decide) hs_sh3 h_Av1_d0u) (sh_5_3 40 86 43 5 0 86 91 d0 dt e3 zp zps 1 0 (17 * dm) (by decide) hs_sh3 h_Av1_dm) (sh_5_3 24 55 19 3 0 72 75 d0 dt e3 zp zps 1 0 (17 * s) (by decide) hs_sh3 h_Av1_s) (sh_5_3 16 31 24 2 0 48 50 d0 dt e3 zp zps 1 0 (17 * t) (by decide) hs_sh3 h_Av1_t) (sh_5_3 63 172 86 10 0 172 182 d0 dt e3 zp zps 1 0 (17 * w) (by decide) hs_sh3 h_Av1_w)
        have hc2 := cert_Av1_sh3_hat d0 dt e3 zps 0 (17 * M0) (17 * Mt1) Wdt d0 (17 * dm) (17 * s) (17 * t) tmS17 (17 * w) (sh_5_3 24 55 19 3 0 55 58 d0 dt e3 zp zps 1 0 (17 * M0) (by decide) hs_sh3 h_Av1_M0) (sh_5_3 7 55 19 3 0 55 58 d0 dt e3 zp zps 1 0 (17 * Mt1) (by decide) hs_sh3 h_Av1_Mt1) (sh_5_3 0 8 4 1 0 15 16 d0 dt e3 zp zps 1 0 Wdt (by decide) hs_sh3 h_Av1_Wdt) (sh_5_3 1 0 0 0 0 0 0 d0 dt e3 zp zps 1 0 d0 (by decide) hs_sh3 h_Av1_d0u) (sh_5_3 40 86 43 5 0 86 91 d0 dt e3 zp zps 1 0 (17 * dm) (by decide) hs_sh3 h_Av1_dm) (sh_5_3 24 55 19 3 0 72 75 d0 dt e3 zp zps 1 0 (17 * s) (by decide) hs_sh3 h_Av1_s) (sh_5_3 16 31 24 2 0 48 50 d0 dt e3 zp zps 1 0 (17 * t) (by decide) hs_sh3 h_Av1_t) (sh_5_3 16 31 24 2 0 31 33 d0 dt e3 zp zps 1 0 tmS17 (by decide) hs_sh3 h_Av1_tmS) (sh_5_3 63 172 86 10 0 172 182 d0 dt e3 zp zps 1 0 (17 * w) (by decide) hs_sh3 h_Av1_w)
        refine ⟨?_, ?_⟩
        · have h1 : (0 : Int) < 83521 * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) := by
            simp only [natCast_mul_eq] at hc1 ⊢; grind
          exact int_lt_unscale 83521 (by decide) 0 _ h1
        · rw [← htmS17, hWdt] at hc2
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * (24 * (Mt1 : Int) * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t -
              (s * dm * w - (dm + M0 * d0) * w)) - (W + 4 * dt3) * ((w : Int) * t - w)) := by
            simp only [natCast_add_eq, natCast_mul_eq] at hc2 ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc2; grind
          exact int_unscale 1419857 (by decide) 0 _ h1

theorem case3_43_4_regimeA_v1_certs
    (k p dt e3 t s ℓ M w dm d0 zp Mt Mt1 M0 r1 tmS17 W Wdt dt3 : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (_h2M : p - ℓ < 2 * M) (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hℓM : ℓ = M + d0 + 2) (htM : t < M)
    (hzp : 4 * p = 43 * k + zp)
    (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1) (hM0 : M0 = Mt1 + d0) (hr1 : r1 = d0 + 1)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hW : W = 4 * e3 + zp + 3) (hdt3 : dt3 = 2 * dt + 3) (hWdt : Wdt = W + 4 * dt3) :
    w < M * t ∧
    (1 : Int) ≤ w * t - w ∧
    (1 : Int) ≤ 2 * dm * t - w ∧
    (1 : Int) ≤ ((dm : Int) * dm - w * r1) * t - (dm * w - w * r1) ∧
    (1 : Int) ≤ ((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w) ∧
    (w : Int) * t - w ≤ (s : Int) * (2 * dm * t - w) ∧
    0 ≤ (s : Int) * (2 * dm * t - w) * W - 2 * (6 * t * ((w : Int) * t - w) - 2 * (2 * s) * (2 * dm * t - w)) ∧
    0 ≤ 24 * (s : Int) * Mt1 * (((dm : Int) * dm - w * r1) * t - (dm * w - w * r1)) - (W + 4 * dt3) * ((w : Int) * t - w) ∧
    0 ≤ 24 * (Mt1 : Int) * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) - (W + 4 * dt3) * ((w : Int) * t - w) := by
  have hM0_s : M0 + 1 = s := by omega
  obtain ⟨h17k, h_Av1_M, h_Av1_M0, h_Av1_Mt, h_Av1_Mt1, h_Av1_W, h_Av1_Wdt, h_Av1_dm, h_Av1_r1, h_Av1_s, h_Av1_t, h_Av1_tmS, h_Av1_w⟩ := case3_43_4_regimeA_v1_lin k p dt e3 t s ℓ M w dm d0 zp Mt Mt1 M0 r1 tmS17 W Wdt dt3
    hp ht ht2 hs hℓ hw hdm h3M hd0_eq hℓM htM hzp hMt hMt1 hM0 hr1 htmS17 hW hdt3 hWdt
  have h_Av1_d0u : 1 * d0 + 0 * dt + 0 * e3 + 0 * zp + 0 * 0 + 0 = d0 := by simp
  have hw_lt_Mt : w < M * t := by
    have hc := cert_Av1_Mj_gt_w d0 dt e3 zp 0 (17 * M) (17 * M0) (17 * s) (17 * t) (17 * w) h_Av1_M h_Av1_M0 h_Av1_s h_Av1_t h_Av1_w
    have h_unsc : s * w < M * t * M0 := mul_17_cube_lt s w M t M0 hc
    have h3 : M * t * M0 ≤ M * t * s := Nat.mul_le_mul_left (M * t) (by omega)
    have h4 : s * w < s * (M * t) := Nat.lt_of_lt_of_le h_unsc (by rw [Nat.mul_comm s (M * t)]; exact h3)
    exact Nat.lt_of_mul_lt_mul_left h4
  have hD1_pos : (1 : Int) ≤ w * t - w := by
    have hc := cert_Av1_D1t d0 dt e3 zp 0 tmS17 (17 * w) h_Av1_tmS h_Av1_w
    rw [← htmS17] at hc
    have h1 : (0 : Int) < 289 * ((w : Int) * t - w) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    have := int_lt_unscale 289 (by decide) 0 ((w : Int) * t - w) h1; omega
  have hS1_pos : (1 : Int) ≤ 2 * dm * t - w := by
    have hc := cert_Av1_S1t d0 dt e3 zp 0 (17 * dm) (17 * t) (17 * w) h_Av1_dm h_Av1_t h_Av1_w
    have h1 : (0 : Int) < 289 * (2 * (dm : Int) * t - w) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    have := int_lt_unscale 289 (by decide) 0 (2 * (dm : Int) * t - w) h1; omega
  have hbqt : (1 : Int) ≤ ((dm : Int) * dm - w * r1) * t - (dm * w - w * r1) := by
    have hc := cert_Av1_bqt d0 dt e3 zp 0 (17 * dm) r1 (17 * t) (17 * w) h_Av1_dm h_Av1_r1 h_Av1_t h_Av1_w
    have h1 : (0 : Int) < 4913 * (((dm : Int) * dm - w * r1) * t - (dm * w - w * r1)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    have := int_lt_unscale 4913 (by decide) 0 _ h1; omega
  have hbat_hat := case3_43_4_regimeA_v1_sh_certs k d0 dt e3 zp t s M w dm Mt1 M0 tmS17 W Wdt dt3
    h17k h_Av1_t h_Av1_s h_Av1_M h_Av1_dm h_Av1_w h_Av1_Mt1 h_Av1_M0 h_Av1_tmS h_Av1_W h_Av1_Wdt h_Av1_d0u
    htmS17 hWdt ht2
  have htail : (w : Int) * t - w ≤ (s : Int) * (2 * dm * t - w) := by
    have hc := cert_Av1_tailt d0 dt e3 zp 0 (17 * dm) (17 * s) (17 * t) tmS17 (17 * w) h_Av1_dm h_Av1_s h_Av1_t h_Av1_tmS h_Av1_w
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * ((w : Int) * t - w) ≤ 4913 * ((s : Int) * (2 * dm * t - w)) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 4913 (by decide) _ _ h1
  have hgt : 0 ≤ (s : Int) * (2 * dm * t - w) * W - 2 * (6 * t * ((w : Int) * t - w) - 2 * (2 * s) * (2 * dm * t - w)) := by
    have hc := cert_Av1_gt d0 dt e3 zp 0 W (17 * dm) (17 * s) (17 * t) tmS17 (17 * w) h_Av1_W h_Av1_dm h_Av1_s h_Av1_t h_Av1_tmS h_Av1_w
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * (2 * dm * t - w) * W - 2 * (6 * t * ((w : Int) * t - w) - 2 * (2 * s) * (2 * dm * t - w))) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 4913 (by decide) 0 _ h1
  have hhqt : 0 ≤ 24 * (s : Int) * Mt1 * (((dm : Int) * dm - w * r1) * t - (dm * w - w * r1)) - (W + 4 * dt3) * ((w : Int) * t - w) := by
    have hc := cert_Av1_hqt d0 dt e3 zp 0 (17 * Mt1) Wdt (17 * dm) r1 (17 * s) (17 * t) tmS17 (17 * w) h_Av1_Mt1 h_Av1_Wdt h_Av1_dm h_Av1_r1 h_Av1_s h_Av1_t h_Av1_tmS h_Av1_w
    rw [← htmS17, hWdt] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (24 * (s : Int) * Mt1 * (((dm : Int) * dm - w * r1) * t - (dm * w - w * r1)) - (W + 4 * dt3) * ((w : Int) * t - w)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  exact ⟨hw_lt_Mt, hD1_pos, hS1_pos, hbqt, hbat_hat.1, htail, hgt, hhqt, hbat_hat.2⟩

theorem case3_43_4_regimeA_v1_core
    (k p dt e3 t s ℓ M w dm d0 zp Mt Mt1 M0 r1 tmS17 W Wdt dt3 D S_num lhs0_num Q0 β Qa B0_num : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hℓM : ℓ = M + d0 + 2) (htM : t < M) (_hdm_pos : 1 ≤ dm)
    (hzp : 4 * p = 43 * k + zp)
    (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1) (hM0 : M0 = Mt1 + d0) (hr1 : r1 = d0 + 1)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hW : W = 4 * e3 + zp + 3) (hdt3 : dt3 = 2 * dt + 3) (hWdt : Wdt = W + 4 * dt3)
    (hD_eq : D = w * t * (t - 1))
    (hS_eq : S_num = s * (2 * t * dm - w))
    (hlhs0_eq : lhs0_num = s * (t * t * dm * dm - w * t * dm))
    (hQ0_eq : Q0 = s * (d0 + 1)) (hβ_eq : β = M0 * d0) (hQa_eq : Qa = dm + β)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) :
    0 < S_num ∧ D ≤ S_num * t ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then 1 * ((6 * D * D - 4 * D * S_num) + 4 * D * S_num * dt) < 12 * S_num * Mt1 * B0_num
     else 1 * D * D * dt < 2 * S_num * Mt1 * B0_num) := by
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have hdm_M : dm = M + d0 := by omega
  have hw_dm : w = dm + M := by omega
  have hwpos : 0 < w := by omega
  have hMpos : 0 < M := by omega
  have hs_pos : 0 < s := by omega
  have hMt1_pos : 1 ≤ Mt1 := by omega
  have hdt_lt : 2 * dt < dt3 := by omega
  obtain ⟨hw_lt_Mt, hD1_pos, hS1_pos, hbqt, hbat, htail, hgt, hhqt, hhat⟩ :=
    case3_43_4_regimeA_v1_certs k p dt e3 t s ℓ M w dm d0 zp Mt Mt1 M0 r1 tmS17 W Wdt dt3
      hp ht ht2 hs hℓ h2M hw hdm h3M hd0_eq hℓM htM hzp hMt hMt1 hM0 hr1 htmS17 hW hdt3 hWdt
  have hw_tdm : w ≤ t * dm := by
    have h1 : M * t ≤ dm * t := Nat.mul_le_mul_right t (by omega : M ≤ dm)
    have h2 : dm * t = t * dm := Nat.mul_comm dm t
    omega
  have hD_pos : 0 < D := by rw [hD_eq]; exact Nat.mul_pos (Nat.mul_pos hwpos (by omega)) (by omega)
  let D1 : Int := w * t - w
  let S1 : Int := 2 * dm * t - w
  let bq : Int := ((dm : Int) * dm - w * r1) * t - (dm * w - w * r1)
  let ba : Int := ((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)
  have hwt_le : w * t * dm ≤ t * t * dm * dm := by
    have := Nat.mul_le_mul_right (t * dm) hw_tdm; grind
  have hwt2_le : w ≤ 2 * t * dm := by
    have : t * dm ≤ 2 * t * dm := by rw [Nat.mul_assoc]; omega
    omega
  have hD_cast : (D : Int) = (t : Int) * D1 := int_D_w_cast D w t (by omega) hD_eq
  have hS_cast : (S_num : Int) = (s : Int) * S1 := by
    rw [hS_eq, natCast_mul_eq, Int.ofNat_sub hwt2_le, natCast_mul_eq]; dsimp only [S1]; grind
  have hlhs0_cast : (lhs0_num : Int) = (s : Int) * (t * t * dm * dm - w * t * dm) := by
    rw [hlhs0_eq, natCast_mul_eq, Int.ofNat_sub hwt_le]; simp only [natCast_mul_eq]
  have hB0_Q0_eq : (lhs0_num : Int) - Q0 * D = s * t * bq := by
    rw [hlhs0_cast, hD_cast, hQ0_eq]; have hr1_c : (r1 : Int) = d0 + 1 := by omega
    rw [natCast_mul_eq]; dsimp only [D1, bq]; grind
  have hB0_Qa_eq : (lhs0_num : Int) - Qa * D = t * ba := by
    rw [hlhs0_cast, hD_cast, hQa_eq, hβ_eq]; simp only [natCast_add_eq, natCast_mul_eq]; dsimp only [D1, ba]; grind
  have hS_pos : 0 < S_num := by
    have : (0 : Int) < S_num := by rw [hS_cast]; exact Int.mul_pos (Int.ofNat_lt.mpr hs_pos) (Int.lt_of_lt_of_le (by decide) hS1_pos)
    exact Int.ofNat_lt.mp this
  have hD_St : D ≤ S_num * t := by
    have h1 := int_D_le_St D S_num t D1 S1 s (Int.natCast_nonneg t) hD_cast hS_cast htail
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h1)
  have hQ0_lt : Q0 * D < lhs0_num := by
    have : (0 : Int) < (s : Int) * t * bq := Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs_pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2))) (Int.lt_of_lt_of_le (by decide) hbqt)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp (hB0_Q0_eq ▸ this))
  have hQa_lt : Qa * D < lhs0_num := by
    have : (0 : Int) < (t : Int) * ba := Int.mul_pos (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2)) (Int.lt_of_lt_of_le (by decide) hbat)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp (hB0_Qa_eq ▸ this))
  have hmax_lt : max Q0 Qa * D < lhs0_num := by
    by_cases hm : Q0 ≤ Qa
    · rw [Nat.max_eq_right hm]; exact hQa_lt
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)]; exact hQ0_lt
  refine ⟨hS_pos, hD_St, hmax_lt, ?_⟩
  have hgt' : 0 ≤ (s : Int) * (2 * (dm : Int) * t - w) * W - 2 * 1 * (6 * t * ((w : Int) * t - w) - 2 * (2 * s) * (2 * dm * t - w)) := by
    grind
  have hgt'_1 : 0 ≤ 1 * (s : Int) * (2 * (dm : Int) * t - w * 1) * W -
      2 * 1 * (6 * t * ((w : Int) * t - w * 1) - 2 * 1 * (2 * s) * (2 * dm * t - w * 1)) := by
    simpa only [Int.one_mul, Int.mul_one] using hgt'
  have hhat_s : 0 ≤ 12 * 2 * (s : Int) * Mt1 * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w)) -
      (s : Int) * 1 * 1 * (W + 2 * 2 * dt3) * ((w : Int) * t - w) := by
    have h1 := int_scale_h_le1 s 24 Mt1 ba (W + 4 * dt3) D1 (Int.natCast_nonneg s) (by exact hhat)
    dsimp only [ba, D1] at h1; grind
  have hhat_s1 : 0 ≤ 12 * 2 * (s : Int) * Mt1 * (((s : Int) * dm * dm - (dm + M0 * d0) * w) * t - (s * dm * w - (dm + M0 * d0) * w) * 1) -
      (s : Int) * 1 * 1 * (W + 2 * 2 * dt3) * ((w : Int) * t - w * 1) := by
    simpa only [Int.one_mul, Int.mul_one] using hhat_s
  have hhqt_s : 0 ≤ 12 * 2 * (s : Int) * Mt1 * (((dm : Int) * dm - w * r1) * t - (dm * w - w * r1)) -
      1 * 1 * 1 * (W + 2 * 2 * dt3) * ((w : Int) * t - w) := by
    grind
  have hhqt_s1 : 0 ≤ 12 * 2 * (s : Int) * Mt1 * (((dm : Int) * dm - w * r1) * t - (dm * w - w * r1) * 1) -
      1 * 1 * 1 * (W + 2 * 2 * dt3) * ((w : Int) * t - w * 1) := by
    simpa only [Int.one_mul, Int.mul_one] using hhqt_s
  have ht_pos_i : (0 : Int) < t := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2)
  have hs_pos_i : (0 : Int) < s := Int.ofNat_lt.mpr hs_pos
  have hMt1_pos_i : (1 : Int) ≤ Mt1 := Int.ofNat_le.mpr hMt1_pos
  have hW_nn : (0 : Int) ≤ W := Int.natCast_nonneg W
  have hw_nn : (0 : Int) ≤ 6 * (2 : Int) * 1 * w := Int.mul_nonneg (by decide) (Int.natCast_nonneg w)
  have hD_pos_i : (0 : Int) < D := Int.ofNat_lt.mpr hD_pos
  have hS_pos_i : (0 : Int) < S_num := Int.ofNat_lt.mpr hS_pos
  have hdt_lt_i : (2 : Int) * dt < dt3 := by
    have := Int.ofNat_lt.mpr hdt_lt; simp only [natCast_mul_eq] at this; exact this
  have h_le_ts : (t : Int) ≤ t * 1 := by rw [Int.mul_one]; exact Int.le_refl _
  have h_le_ss : (1 : Int) * s ≤ 1 * s := Int.le_refl _
  have h_le_2s : 2 * (s : Int) ≤ 2 * s := Int.le_refl _
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    have h4D_6D : 4 * D * S_num ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (2 * D) (Nat.le_of_lt hlow); grind
    simp only [natCast_add_eq, natCast_mul_eq, Int.ofNat_sub h4D_6D]
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = t * ba := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]; exact hB0_Qa_eq
      have hBdef : (s : Int) * t * ba ≤ (s : Int) * B0_num := by rw [hB0_eq_i]; grind
      have hbridge := case3_lowS_bridge D S_num B0_num t t t 1 w w (2 * dm) w
        ((s : Int) * dm * dm - (dm + M0 * d0) * w) (s * dm * w - (dm + M0 * d0) * w)
        2 s (2 * s) W Mt1 1 1 dt3 s 1 dt s ba
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i (by decide) (by decide)
        (by decide) hs_pos_i hMt1_pos_i hs_pos_i hw_nn hW_nn
        hD_cast hS_cast hD_pos_i hS_pos_i (Int.le_refl _) h_le_ss hBdef rfl
        (Int.le_trans (by decide) hbat) hgt' hgt'_1 hhat_s hhat_s1 hdt_lt_i
      grind
    · have hB0_eq_i : (B0_num : Int) = s * t * bq := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]; exact hB0_Q0_eq
      have hBdef : (s : Int) * t * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; grind
      have hbridge := case3_lowS_bridge D S_num B0_num t t t 1 w w (2 * dm) w
        ((dm : Int) * dm - w * r1) (dm * w - w * r1)
        2 s (2 * s) W Mt1 1 1 dt3 s 1 dt 1 bq
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i (by decide) (by decide)
        (by decide) hs_pos_i hMt1_pos_i (by decide) hw_nn hW_nn
        hD_cast hS_cast hD_pos_i hS_pos_i (Int.le_refl _) h_le_ss hBdef rfl
        (Int.le_trans (by decide) hbqt) hgt' hgt'_1 hhqt_s hhqt_s1 hdt_lt_i
      grind
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    simp only [natCast_mul_eq]
    have h3D_2S : 3 * (D : Int) ≤ 2 * S_num := by
      have := Int.ofNat_le.mpr (Nat.le_of_not_lt hlow); simp only [natCast_mul_eq] at this; exact this
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = t * ba := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]; exact hB0_Qa_eq
      have hBdef : (s : Int) * t * ba ≤ (s : Int) * B0_num := by rw [hB0_eq_i]; grind
      have hbridge := case3_highS_of_h D S_num B0_num t t t 1 w w
        ((s : Int) * dm * dm - (dm + M0 * d0) * w) (s * dm * w - (dm + M0 * d0) * w)
        2 s W Mt1 1 1 dt3 s 1 dt s ba
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i (by decide) (by decide)
        (by decide) hMt1_pos_i hs_pos_i hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide) hbat) h3D_2S h_le_ss hBdef rfl
        hhat_s hhat_s1 hdt_lt_i
      grind
    · have hB0_eq_i : (B0_num : Int) = s * t * bq := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]; exact hB0_Q0_eq
      have hBdef : (s : Int) * t * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; grind
      have hbridge := case3_highS_of_h D S_num B0_num t t t 1 w w
        ((dm : Int) * dm - w * r1) (dm * w - w * r1)
        2 s W Mt1 1 1 dt3 s 1 dt 1 bq
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i (by decide) (by decide)
        (by decide) hMt1_pos_i (by decide) hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide) hbqt) h3D_2S h_le_ss hBdef rfl
        hhqt_s hhqt_s1 hdt_lt_i
      grind

theorem case3_43_4_regimeA_v1
    (k p dt e3 t s ℓ M w dm d0 : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hw : w = p - M) (hdm : dm = p - 2 * M)
    (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hℓM : ℓ = M + d0 + 2) (htM : t < M) (hdm_pos : 1 ≤ dm) :
    let D := w * t * (t - 1)
    let S_num := s * (2 * t * dm - w)
    let lhs0_num := s * (t * t * dm * dm - w * t * dm)
    let Q0 := s * (d0 + 1)
    let β := (M - t + 1 + d0) * d0
    let Qa := dm + β
    let B0_num := lhs0_num - max Q0 Qa * D
    0 < S_num ∧ D ≤ S_num * t ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then 1 * ((6 * D * D - 4 * D * S_num) + 4 * D * S_num * dt) < 12 * S_num * (M - t + 1) * B0_num
     else 1 * D * D * dt < 2 * S_num * (M - t + 1) * B0_num) := by
  intro D S_num lhs0_num Q0 β Qa B0_num
  let zp := 4 * p - 43 * k
  have hzp : 4 * p = 43 * k + zp := by omega
  let Mt := M - t
  let Mt1 := Mt + 1
  let M0 := Mt1 + d0
  let r1 := d0 + 1
  let tmS17 := 17 * (t - 1)
  let W := 4 * e3 + zp + 3
  let dt3 := 2 * dt + 3
  let Wdt := W + 4 * dt3
  have hMt : t + Mt = M := by dsimp only [Mt]; omega
  exact case3_43_4_regimeA_v1_core k p dt e3 t s ℓ M w dm d0 zp Mt Mt1 M0 r1 tmS17 W Wdt dt3
    D S_num lhs0_num Q0 β Qa B0_num
    hp ht ht2 hs hℓ h2M hw hdm h3M hd0_eq hℓM htM hdm_pos hzp hMt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem case3_43_4_regimeB_r2_lin
    (k p dt e3 t s ℓ M w dm u zp Mt Mt1 UB dt3 W Wdt tmS17 U_gap : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (hu : p + 1 + u = 3 * M)
    (hℓM : ℓ = 2 + M) (_htM : t < M) (hzp : 4 * p = 43 * k + zp)
    (hMt_eq : t + Mt = M) (hMt1_eq : Mt1 = Mt + 1) (hUB_eq : UB = u + 2)
    (hdt3_eq : dt3 = 2 * dt + 3) (hW_eq : W = 5 * u + 2 * dt + 16 * e3 + zp + 12)
    (hWdt_eq : Wdt = W + 8 * dt3) (htmS17 : 17 * (t - 1) = tmS17) (hU_eq : U_gap = ℓ - 1 - dm) :
    17 * k = 4 * u + 24 * dt + 12 * e3 + zp + 28 ∧
    8 * u + 31 * dt + 24 * e3 + 2 * zp + 56 = 17 * t ∧
    12 * u + 55 * dt + 19 * e3 + 3 * zp + 84 = 17 * s ∧
    3 * u + 86 * dt + 43 * e3 + 5 * zp + 89 = 17 * dm ∧
    23 * u + 172 * dt + 86 * e3 + 10 * zp + 195 = 17 * w ∧
    12 * u + 55 * dt + 19 * e3 + 3 * zp + 50 = 17 * Mt ∧
    12 * u + 55 * dt + 19 * e3 + 3 * zp + 67 = 17 * Mt1 ∧
    8 * u + 31 * dt + 24 * e3 + 2 * zp + 39 = tmS17 ∧
    20 * u + 86 * dt + 43 * e3 + 5 * zp + 106 = 17 * M ∧
    1 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = UB ∧
    5 * u + 2 * dt + 16 * e3 + 1 * zp + 12 = W ∧
    5 * u + 18 * dt + 16 * e3 + 1 * zp + 36 = Wdt ∧
    0 * u + 1 * dt + 0 * e3 + 0 * zp + 0 = dt ∧
    U_gap = UB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem case3_43_4_regimeB_r3_lin1
    (k p dt e3 t s ℓ M w dm r x0 u zp Mt Mt1 Y sMB tmS17 : Nat)
    (_hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (hr : r = ℓ - M)
    (hx0_eq : x0 + 3 = r) (hu_eq : p + 1 + u = 3 * M)
    (hzp : 4 * p = 43 * k + zp)
    (hMt_eq : t + Mt = M) (hMt1_eq : Mt1 = Mt + 1) (hY_eq : Y = Mt1 + 1) (hsMB_eq : sMB = s + Mt1)
    (htmS17 : 17 * (t - 1) = tmS17) (_ht2 : 2 ≤ t) :
    17 * k = 12 * x0 + 4 * u + 24 * dt + 12 * e3 + zp + 40 ∧
    24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t ∧
    36 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s ∧
    43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm ∧
    86 * x0 + 23 * u + 172 * dt + 86 * e3 + 10 * zp + 281 = 17 * w ∧
    19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1 ∧
    19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 103 = 17 * Y ∧
    55 * x0 + 24 * u + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB ∧
    24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS17 ∧
    43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem case3_43_4_regimeB_r3_lin2
    (p x0 u dt e3 zp v UB dt3 WL WLdt linL ℓ M dm U_gap : Nat)
    (hdm : dm = p - 2 * M) (hdm_pos : 1 ≤ dm) (hU_eq : U_gap = ℓ - 1 - dm)
    (hx0_eq : x0 + 3 = ℓ - M) (hu_eq : p + 1 + u = 3 * M)
    (hv_eq : v = x0 + 2) (hUB_eq : UB = x0 + u + 3) (hdt3_eq : dt3 = 2 * dt + 3)
    (hWL_eq : WL = 5 * v + 3 * u + 2 * dt + 10 * e3 + zp) (hWLdt_eq : WLdt = WL + 8 * dt3)
    (hlinL_eq : linL = 100 + 30 * v + 56 * u + 200 * dt + 100 * e3 + 10 * zp)
    (_h2M : p - ℓ < 2 * M) (_hr3 : 3 ≤ ℓ - M) :
    U_gap = UB ∧
    1 * x0 + 0 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = v ∧
    1 * x0 + 1 * u + 0 * dt + 0 * e3 + 0 * zp + 3 = UB ∧
    0 * x0 + 0 * u + 2 * dt + 0 * e3 + 0 * zp + 3 = dt3 ∧
    5 * x0 + 3 * u + 2 * dt + 10 * e3 + 1 * zp + 10 = WL ∧
    5 * x0 + 3 * u + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt ∧
    30 * x0 + 56 * u + 200 * dt + 100 * e3 + 10 * zp + 160 = linL := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega


theorem nat_lt_unscale (c : Nat) (_hc : 0 < c) (a b : Nat) (h : c * a < c * b) : a < b := by
  exact Nat.lt_of_mul_lt_mul_left h

theorem case3_43_4_w_lt
    (k p dt e3 t s ℓ M w dm d0 r : Nat)
    (_hk : 1 ≤ k) (hp : 43 * k ≤ 4 * p)
    (ht : t + dt = 2 * k) (_ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hMℓ : M < ℓ)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hd0 : d0 = if 3 * M ≤ p then p - 3 * M else 0)
    (hr : r = ℓ - M) :
    w < (M - t + 2) * dm := by
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have htM : t < M := by omega
  have hMℓ_pos : 1 ≤ r := by omega
  have h2M_lt_p : 2 * M < p := by omega
  have hdm_pos : 1 ≤ dm := by omega
  have hw_dm : w = dm + M := by omega
  let zp := 4 * p - 43 * k
  have hzp : 4 * p = 43 * k + zp := by omega
  let Mt := M - t
  have hMt : t + Mt = M := by dsimp only [Mt]; omega
  by_cases h3M : 3 * M ≤ p
  · have hd0_eq : d0 = p - 3 * M := by simp [hd0, h3M]
    by_cases hv0 : r ≤ d0 + 1
    · by_cases hd00 : d0 = 0
      · have hr1 : r = 1 := by omega
        have h17k : 17 * k = 24 * dt + 12 * e3 + zp + 12 := by omega
        have hlt_i := cert_Ar1_r1_A0 dt e3 zp 0 0 (17 * (Mt + 2)) (17 * dm) (17 * w) (by omega) (by omega) (by omega)
        have hmul : 289 * w < 289 * ((Mt + 2) * dm) := by
          have h1 := Int.ofNat_lt.mp (by
            have : ((17 * (17 * w) : Nat) : Int) < (((17 * (Mt + 2)) * (17 * dm) : Nat) : Int) := by
              simp only [natCast_mul_eq] at hlt_i ⊢; exact hlt_i
            exact this)
          grind
        exact nat_lt_unscale 289 (by decide) w ((Mt + 2) * dm) hmul
      · let d0p := d0 - 1
        have hr1 : r = d0 + 1 := by omega
        have h17k : 17 * k = 8 * d0p + 24 * dt + 12 * e3 + zp + 20 := by dsimp only [d0p]; omega
        have hlt_i := cert_Av0_wlt d0p dt e3 zp 0 (17 * Mt) (17 * dm) (17 * w) (by (try dsimp only [d0p, Mt]); omega) (by (try dsimp only [d0p, Mt]); omega) (by (try dsimp only [d0p, Mt]); omega)
        have hmul : 289 * w < 289 * ((Mt + 2) * dm) := by
          have h1 := Int.ofNat_lt.mp (by
            have : ((17 * (17 * w) : Nat) : Int) < (((17 * Mt + 34) * (17 * dm) : Nat) : Int) := by
              simp only [natCast_add_eq, natCast_mul_eq] at hlt_i ⊢; omega
            exact this)
          grind
        exact nat_lt_unscale 289 (by decide) w ((Mt + 2) * dm) hmul
    · by_cases hr2 : r = d0 + 2
      · have h17k : 17 * k = 8 * d0 + 24 * dt + 12 * e3 + zp + 24 := by omega
        have hlt_i := cert_Av1_wlt d0 dt e3 zp 0 (17 * Mt) (17 * dm) (17 * w) (by (try dsimp only [Mt]); omega) (by (try dsimp only [Mt]); omega) (by (try dsimp only [Mt]); omega)
        have hmul : 289 * w < 289 * ((Mt + 2) * dm) := by
          have h1 := Int.ofNat_lt.mp (by
            have : ((17 * (17 * w) : Nat) : Int) < (((17 * Mt + 34) * (17 * dm) : Nat) : Int) := by
              simp only [natCast_add_eq, natCast_mul_eq] at hlt_i ⊢; omega
            exact this)
          grind
        exact nat_lt_unscale 289 (by decide) w ((Mt + 2) * dm) hmul
      · let x1 := r - d0 - 3
        have h17k : 17 * k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36 := by dsimp only [x1]; omega
        have hlt_i := cert_A_wlt d0 x1 dt e3 zp (17 * Mt) (17 * dm) (17 * w) (by (try dsimp only [x1, Mt]); omega) (by (try dsimp only [x1, Mt]); omega) (by (try dsimp only [x1, Mt]); omega)
        have hmul : 289 * w < 289 * ((Mt + 2) * dm) := by
          have h1 := Int.ofNat_lt.mp (by
            have : ((17 * (17 * w) : Nat) : Int) < (((17 * Mt + 34) * (17 * dm) : Nat) : Int) := by
              simp only [natCast_add_eq, natCast_mul_eq] at hlt_i ⊢; omega
            exact this)
          grind
        exact nat_lt_unscale 289 (by decide) w ((Mt + 2) * dm) hmul
  · have hd0_eq : d0 = 0 := by simp [hd0, h3M]
    let u := 3 * M - p - 1
    have hu : p + 1 + u = 3 * M := by dsimp only [u]; omega
    by_cases hr1 : r = 1
    · have h17k : 17 * k = 4 * u + 24 * dt + 12 * e3 + zp + 16 := by omega
      have hlt_i := cert_Br1_r1_B0 u dt e3 zp 0 (17 * (Mt + 2)) (17 * dm) (17 * w) (by (try dsimp only [u, Mt]); omega) (by (try dsimp only [u, Mt]); omega) (by (try dsimp only [u, Mt]); omega)
      have hmul : 289 * w < 289 * ((Mt + 2) * dm) := by
        have h1 := Int.ofNat_lt.mp (by
          have : ((17 * (17 * w) : Nat) : Int) < (((17 * (Mt + 2)) * (17 * dm) : Nat) : Int) := by
            simp only [natCast_mul_eq] at hlt_i ⊢; exact hlt_i
          exact this)
        grind
      exact nat_lt_unscale 289 (by decide) w ((Mt + 2) * dm) hmul
    · by_cases hr2 : r = 2
      · have h17k : 17 * k = 4 * u + 24 * dt + 12 * e3 + zp + 28 := by omega
        have hlt_i := cert_B2_0_wlt u dt e3 zp 0 (17 * Mt) (17 * dm) (17 * w) (by (try dsimp only [u, Mt]); omega) (by (try dsimp only [u, Mt]); omega) (by (try dsimp only [u, Mt]); omega)
        have hmul : 289 * w < 289 * ((Mt + 2) * dm) := by
          have h1 := Int.ofNat_lt.mp (by
            have : ((17 * (17 * w) : Nat) : Int) < (((17 * Mt + 34) * (17 * dm) : Nat) : Int) := by
              simp only [natCast_add_eq, natCast_mul_eq] at hlt_i ⊢; omega
            exact this)
          grind
        exact nat_lt_unscale 289 (by decide) w ((Mt + 2) * dm) hmul
      · let x0 := r - 3
        have h17k : 17 * k = 12 * x0 + 4 * u + 24 * dt + 12 * e3 + zp + 40 := by dsimp only [x0]; omega
        have hlt_i := cert_B0_wlt x0 u dt e3 zp (17 * Mt) (17 * dm) (17 * w) (by (try dsimp only [x0, u, Mt]); omega) (by (try dsimp only [x0, u, Mt]); omega) (by (try dsimp only [x0, u, Mt]); omega)
        have hmul : 289 * w < 289 * ((Mt + 2) * dm) := by
          have h1 := Int.ofNat_lt.mp (by
            have : ((17 * (17 * w) : Nat) : Int) < (((17 * Mt + 34) * (17 * dm) : Nat) : Int) := by
              simp only [natCast_add_eq, natCast_mul_eq] at hlt_i ⊢; omega
            exact this)
          grind
        exact nat_lt_unscale 289 (by decide) w ((Mt + 2) * dm) hmul

theorem case3_43_4_regimeA_lin1
    (k p dt e3 t s ℓ M w dm d0 r x1 zp Mt Mt1 M0 Y sMA tmS17 : Nat)
    (_hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hr : r = ℓ - M) (hr_ge : d0 + 3 ≤ r) (hx1_eq : x1 = r - d0 - 3)
    (hzp : 4 * p = 43 * k + zp) (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1)
    (hM0 : M0 = Mt1 + d0) (hY : Y = M0 + 1) (hsMA : sMA = s + M0)
    (htmS17 : 17 * (t - 1) = tmS17) (ht2 : 2 ≤ t) :
    17 * k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36 ∧
    tmS17 = 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 ∧
    16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = 17 * t ∧
    24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = 17 * s ∧
    23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * M ∧
    40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * dm ∧
    63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = 17 * w ∧
    7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * Mt1 ∧
    24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * M0 ∧
    24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = 17 * Y ∧
    48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = 17 * sMA := by
  have h17k : 17 * k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36 := by omega
  have ht17 : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = 17 * t := by omega
  have htmS : tmS17 = 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 := by omega
  have hs17 : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = 17 * s := by omega
  have hM17 : 23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * M := by omega
  have hdm17 : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * dm := by omega
  have hw17 : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = 17 * w := by omega
  have hMt17 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 57 = 17 * Mt := by omega
  have hMt1_17 : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * Mt1 := by omega
  have hM0_17 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * M0 := by omega
  have hY17 : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = 17 * Y := by omega
  have hsMA17 : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = 17 * sMA := by omega
  exact ⟨h17k, htmS, ht17, hs17, hM17, hdm17, hw17, hMt1_17, hM0_17, hY17, hsMA17⟩

theorem case3_43_4_regimeA_lin2
    (k p dt e3 t s ℓ M w dm d0 r st r' s' α x1 v zp Mt Mt1 M0 WL dt3 WLdt WR WRdt U_gap : Nat)
    (_hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (_h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hr : r = ℓ - M) (hr_ge : d0 + 3 ≤ r) (hr'_eq : r' + st = r) (hs'_eq : s' + st = s)
    (_hd0_lt_r' : d0 < r') (hd02 : d0 + 2 ≤ r') (hα_eq : α = r' - 1 - d0)
    (hx1_eq : x1 = r - d0 - 3) (hv_eq : v = x1 + 2)
    (_hzp : 4 * p = 43 * k + zp) (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1)
    (hM0 : M0 = Mt1 + d0)
    (hWL : WL = 4 * d0 + 3 * x1 + 6 * e3 + 2 * zp + 26)
    (hdt3 : dt3 = 2 * dt + 3) (hWLdt : WLdt = WL + 4 * dt3)
    (hWR : WR = x1 + 4 * e3 + zp + 2) (hWRdt : WRdt = WR + 2 * dt3) (hU : U_gap = ℓ - 1 - dm) :
    0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = v ∧
    1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r - 1 ∧
    4 * d0 + 3 * x1 + 0 * dt + 6 * e3 + 2 * zp + 26 = WL ∧
    0 * d0 + 0 * x1 + 2 * dt + 0 * e3 + 0 * zp + 3 = dt3 ∧
    4 * d0 + 3 * x1 + 8 * dt + 6 * e3 + 2 * zp + 38 = WLdt ∧
    0 * d0 + 1 * x1 + 0 * dt + 4 * e3 + 1 * zp + 2 = WR ∧
    0 * d0 + 1 * x1 + 4 * dt + 4 * e3 + 1 * zp + 8 = WRdt ∧
    U_gap = v ∧
    1 ≤ α ∧ α ≤ v ∧ s' = M0 + α ∧ s = M0 + v ∧
    d0 ≤ dm ∧ dm = M + d0 ∧ w = dm + M ∧
    2 * dt < dt3 ∧ 1 ≤ r ∧ 1 ≤ s' ∧ 1 ≤ w ∧ 1 ≤ M ∧ 1 ≤ M0 ∧ 1 ≤ s ∧ 1 ≤ Mt1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem case3_43_4_regimeA_BrR_sh_certs
    (_k d0 x1 dt e3 zp t s M dm w Mt1 M0 sMA v WR WRdt dt3 : Nat)
    (_h17k : 17 * _k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36)
    (ht17_lin : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = 17 * t)
    (hs17_lin : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = 17 * s)
    (hM17_lin : 23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * M)
    (hdm17_lin : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * dm)
    (hw17_lin : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = 17 * w)
    (hMt1_17_lin : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * Mt1)
    (hM0_17_lin : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * M0)
    (hsMA17_lin : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = 17 * sMA)
    (hvA_lin : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (hWRdt_lin : 0 * d0 + 1 * x1 + 4 * dt + 4 * e3 + 1 * zp + 8 = WRdt)
    (hWRdt_eq : WRdt = WR + 2 * dt3) :
    (1 ≤ ((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) ∧
    (0 ≤ 12 * (Mt1 : Int) * M * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) -
      v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s))) := by
  have hWRdt_i : (WRdt : Int) = WR + 2 * dt3 := by
    rw [hWRdt_eq]; simp only [natCast_add_eq, natCast_mul_eq]; rfl
  by_cases hsd0 : 1 ≤ d0
  · let d0s := d0 - 1
    have hs_sh0 : d0 = d0s + 1 := (Nat.sub_add_cancel hsd0).symm
    have hc1 := cert_A_sh0_ga_loR d0s x1 dt e3 zp (17 * M0) (17 * dm) (17 * s) (17 * sMA) (17 * t) (17 * w) (sh_5_0 24 19 55 19 3 74 98 d0 d0s 1 x1 dt e3 zp (17 * M0) (by decide) hs_sh0 hM0_17_lin) (sh_5_0 40 43 86 43 5 129 169 d0 d0s 1 x1 dt e3 zp (17 * dm) (by decide) hs_sh0 hdm17_lin) (sh_5_0 24 36 55 19 3 108 132 d0 d0s 1 x1 dt e3 zp (17 * s) (by decide) hs_sh0 hs17_lin) (sh_5_0 48 55 110 38 6 182 230 d0 d0s 1 x1 dt e3 zp (17 * sMA) (by decide) hs_sh0 hsMA17_lin) (sh_5_0 16 24 31 24 2 72 88 d0 d0s 1 x1 dt e3 zp (17 * t) (by decide) hs_sh0 ht17_lin) (sh_5_0 63 86 172 86 10 258 321 d0 d0s 1 x1 dt e3 zp (17 * w) (by decide) hs_sh0 hw17_lin)
    have hc2 := cert_A_sh0_ha_loR d0s x1 dt e3 zp (17 * M) (17 * M0) (17 * Mt1) WRdt (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) (sh_5_0 23 43 86 43 5 129 152 d0 d0s 1 x1 dt e3 zp (17 * M) (by decide) hs_sh0 hM17_lin) (sh_5_0 24 19 55 19 3 74 98 d0 d0s 1 x1 dt e3 zp (17 * M0) (by decide) hs_sh0 hM0_17_lin) (sh_5_0 7 19 55 19 3 74 81 d0 d0s 1 x1 dt e3 zp (17 * Mt1) (by decide) hs_sh0 hMt1_17_lin) (sh_5_0 0 1 4 4 1 8 8 d0 d0s 1 x1 dt e3 zp WRdt (by decide) hs_sh0 hWRdt_lin) (sh_5_0 40 43 86 43 5 129 169 d0 d0s 1 x1 dt e3 zp (17 * dm) (by decide) hs_sh0 hdm17_lin) (sh_5_0 24 36 55 19 3 108 132 d0 d0s 1 x1 dt e3 zp (17 * s) (by decide) hs_sh0 hs17_lin) (sh_5_0 48 55 110 38 6 182 230 d0 d0s 1 x1 dt e3 zp (17 * sMA) (by decide) hs_sh0 hsMA17_lin) (sh_5_0 16 24 31 24 2 72 88 d0 d0s 1 x1 dt e3 zp (17 * t) (by decide) hs_sh0 ht17_lin) (sh_5_0 0 1 0 0 0 2 2 d0 d0s 1 x1 dt e3 zp v (by decide) hs_sh0 hvA_lin) (sh_5_0 63 86 172 86 10 258 321 d0 d0s 1 x1 dt e3 zp (17 * w) (by decide) hs_sh0 hw17_lin)
    refine ⟨?_, ?_⟩
    · have h1 : (0 : Int) < 83521 * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) := by
        simp only [natCast_mul_eq] at hc1 ⊢; grind
      exact int_lt_unscale 83521 (by decide) 0 _ h1
    · have h1 : (24137569 : Int) * 0 ≤ 24137569 * (12 * (Mt1 : Int) * M * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) -
          v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s))) := by
        rw [← hWRdt_i] at ⊢; simp only [natCast_mul_eq] at hc2 ⊢; grind
      exact int_unscale 24137569 (by decide) 0 _ h1
  · by_cases hsx1 : 2 ≤ x1
    · let x1s := x1 - 2
      have hs_sh1 : x1 = x1s + 2 := (Nat.sub_add_cancel hsx1).symm
      have hc1 := cert_A_sh1_ga_loR d0 x1s dt e3 zp (17 * M0) (17 * dm) (17 * s) (17 * sMA) (17 * t) (17 * w) (sh_5_1 24 19 55 19 3 74 112 d0 x1 x1s 2 dt e3 zp (17 * M0) (by decide) hs_sh1 hM0_17_lin) (sh_5_1 40 43 86 43 5 129 215 d0 x1 x1s 2 dt e3 zp (17 * dm) (by decide) hs_sh1 hdm17_lin) (sh_5_1 24 36 55 19 3 108 180 d0 x1 x1s 2 dt e3 zp (17 * s) (by decide) hs_sh1 hs17_lin) (sh_5_1 48 55 110 38 6 182 292 d0 x1 x1s 2 dt e3 zp (17 * sMA) (by decide) hs_sh1 hsMA17_lin) (sh_5_1 16 24 31 24 2 72 120 d0 x1 x1s 2 dt e3 zp (17 * t) (by decide) hs_sh1 ht17_lin) (sh_5_1 63 86 172 86 10 258 430 d0 x1 x1s 2 dt e3 zp (17 * w) (by decide) hs_sh1 hw17_lin)
      have hc2 := cert_A_sh1_ha_loR d0 x1s dt e3 zp (17 * M) (17 * M0) (17 * Mt1) WRdt (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) (sh_5_1 23 43 86 43 5 129 215 d0 x1 x1s 2 dt e3 zp (17 * M) (by decide) hs_sh1 hM17_lin) (sh_5_1 24 19 55 19 3 74 112 d0 x1 x1s 2 dt e3 zp (17 * M0) (by decide) hs_sh1 hM0_17_lin) (sh_5_1 7 19 55 19 3 74 112 d0 x1 x1s 2 dt e3 zp (17 * Mt1) (by decide) hs_sh1 hMt1_17_lin) (sh_5_1 0 1 4 4 1 8 10 d0 x1 x1s 2 dt e3 zp WRdt (by decide) hs_sh1 hWRdt_lin) (sh_5_1 40 43 86 43 5 129 215 d0 x1 x1s 2 dt e3 zp (17 * dm) (by decide) hs_sh1 hdm17_lin) (sh_5_1 24 36 55 19 3 108 180 d0 x1 x1s 2 dt e3 zp (17 * s) (by decide) hs_sh1 hs17_lin) (sh_5_1 48 55 110 38 6 182 292 d0 x1 x1s 2 dt e3 zp (17 * sMA) (by decide) hs_sh1 hsMA17_lin) (sh_5_1 16 24 31 24 2 72 120 d0 x1 x1s 2 dt e3 zp (17 * t) (by decide) hs_sh1 ht17_lin) (sh_5_1 0 1 0 0 0 2 4 d0 x1 x1s 2 dt e3 zp v (by decide) hs_sh1 hvA_lin) (sh_5_1 63 86 172 86 10 258 430 d0 x1 x1s 2 dt e3 zp (17 * w) (by decide) hs_sh1 hw17_lin)
      refine ⟨?_, ?_⟩
      · have h1 : (0 : Int) < 83521 * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) := by
          simp only [natCast_mul_eq] at hc1 ⊢; grind
        exact int_lt_unscale 83521 (by decide) 0 _ h1
      · have h1 : (24137569 : Int) * 0 ≤ 24137569 * (12 * (Mt1 : Int) * M * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) -
            v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s))) := by
          rw [← hWRdt_i] at ⊢; simp only [natCast_mul_eq] at hc2 ⊢; grind
        exact int_unscale 24137569 (by decide) 0 _ h1
    · by_cases hsdt : 1 ≤ dt
      · let dts := dt - 1
        have hs_sh2 : dt = dts + 1 := (Nat.sub_add_cancel hsdt).symm
        have hc1 := cert_A_sh2_ga_loR d0 x1 dts e3 zp (17 * M0) (17 * dm) (17 * s) (17 * sMA) (17 * t) (17 * w) (sh_5_2 24 19 55 19 3 74 129 d0 x1 dt dts 1 e3 zp (17 * M0) (by decide) hs_sh2 hM0_17_lin) (sh_5_2 40 43 86 43 5 129 215 d0 x1 dt dts 1 e3 zp (17 * dm) (by decide) hs_sh2 hdm17_lin) (sh_5_2 24 36 55 19 3 108 163 d0 x1 dt dts 1 e3 zp (17 * s) (by decide) hs_sh2 hs17_lin) (sh_5_2 48 55 110 38 6 182 292 d0 x1 dt dts 1 e3 zp (17 * sMA) (by decide) hs_sh2 hsMA17_lin) (sh_5_2 16 24 31 24 2 72 103 d0 x1 dt dts 1 e3 zp (17 * t) (by decide) hs_sh2 ht17_lin) (sh_5_2 63 86 172 86 10 258 430 d0 x1 dt dts 1 e3 zp (17 * w) (by decide) hs_sh2 hw17_lin)
        have hc2 := cert_A_sh2_ha_loR d0 x1 dts e3 zp (17 * M) (17 * M0) (17 * Mt1) WRdt (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) (sh_5_2 23 43 86 43 5 129 215 d0 x1 dt dts 1 e3 zp (17 * M) (by decide) hs_sh2 hM17_lin) (sh_5_2 24 19 55 19 3 74 129 d0 x1 dt dts 1 e3 zp (17 * M0) (by decide) hs_sh2 hM0_17_lin) (sh_5_2 7 19 55 19 3 74 129 d0 x1 dt dts 1 e3 zp (17 * Mt1) (by decide) hs_sh2 hMt1_17_lin) (sh_5_2 0 1 4 4 1 8 12 d0 x1 dt dts 1 e3 zp WRdt (by decide) hs_sh2 hWRdt_lin) (sh_5_2 40 43 86 43 5 129 215 d0 x1 dt dts 1 e3 zp (17 * dm) (by decide) hs_sh2 hdm17_lin) (sh_5_2 24 36 55 19 3 108 163 d0 x1 dt dts 1 e3 zp (17 * s) (by decide) hs_sh2 hs17_lin) (sh_5_2 48 55 110 38 6 182 292 d0 x1 dt dts 1 e3 zp (17 * sMA) (by decide) hs_sh2 hsMA17_lin) (sh_5_2 16 24 31 24 2 72 103 d0 x1 dt dts 1 e3 zp (17 * t) (by decide) hs_sh2 ht17_lin) (sh_5_2 0 1 0 0 0 2 2 d0 x1 dt dts 1 e3 zp v (by decide) hs_sh2 hvA_lin) (sh_5_2 63 86 172 86 10 258 430 d0 x1 dt dts 1 e3 zp (17 * w) (by decide) hs_sh2 hw17_lin)
        refine ⟨?_, ?_⟩
        · have h1 : (0 : Int) < 83521 * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) := by
            simp only [natCast_mul_eq] at hc1 ⊢; grind
          exact int_lt_unscale 83521 (by decide) 0 _ h1
        · have h1 : (24137569 : Int) * 0 ≤ 24137569 * (12 * (Mt1 : Int) * M * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) -
              v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s))) := by
            rw [← hWRdt_i] at ⊢; simp only [natCast_mul_eq] at hc2 ⊢; grind
          exact int_unscale 24137569 (by decide) 0 _ h1
      · by_cases hse3 : 1 ≤ e3
        · let e3s := e3 - 1
          have hs_sh3 : e3 = e3s + 1 := (Nat.sub_add_cancel hse3).symm
          have hc1 := cert_A_sh3_ga_loR d0 x1 dt e3s zp (17 * M0) (17 * dm) (17 * s) (17 * sMA) (17 * t) (17 * w) (sh_5_3 24 19 55 19 3 74 93 d0 x1 dt e3 e3s 1 zp (17 * M0) (by decide) hs_sh3 hM0_17_lin) (sh_5_3 40 43 86 43 5 129 172 d0 x1 dt e3 e3s 1 zp (17 * dm) (by decide) hs_sh3 hdm17_lin) (sh_5_3 24 36 55 19 3 108 127 d0 x1 dt e3 e3s 1 zp (17 * s) (by decide) hs_sh3 hs17_lin) (sh_5_3 48 55 110 38 6 182 220 d0 x1 dt e3 e3s 1 zp (17 * sMA) (by decide) hs_sh3 hsMA17_lin) (sh_5_3 16 24 31 24 2 72 96 d0 x1 dt e3 e3s 1 zp (17 * t) (by decide) hs_sh3 ht17_lin) (sh_5_3 63 86 172 86 10 258 344 d0 x1 dt e3 e3s 1 zp (17 * w) (by decide) hs_sh3 hw17_lin)
          have hc2 := cert_A_sh3_ha_loR d0 x1 dt e3s zp (17 * M) (17 * M0) (17 * Mt1) WRdt (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) (sh_5_3 23 43 86 43 5 129 172 d0 x1 dt e3 e3s 1 zp (17 * M) (by decide) hs_sh3 hM17_lin) (sh_5_3 24 19 55 19 3 74 93 d0 x1 dt e3 e3s 1 zp (17 * M0) (by decide) hs_sh3 hM0_17_lin) (sh_5_3 7 19 55 19 3 74 93 d0 x1 dt e3 e3s 1 zp (17 * Mt1) (by decide) hs_sh3 hMt1_17_lin) (sh_5_3 0 1 4 4 1 8 12 d0 x1 dt e3 e3s 1 zp WRdt (by decide) hs_sh3 hWRdt_lin) (sh_5_3 40 43 86 43 5 129 172 d0 x1 dt e3 e3s 1 zp (17 * dm) (by decide) hs_sh3 hdm17_lin) (sh_5_3 24 36 55 19 3 108 127 d0 x1 dt e3 e3s 1 zp (17 * s) (by decide) hs_sh3 hs17_lin) (sh_5_3 48 55 110 38 6 182 220 d0 x1 dt e3 e3s 1 zp (17 * sMA) (by decide) hs_sh3 hsMA17_lin) (sh_5_3 16 24 31 24 2 72 96 d0 x1 dt e3 e3s 1 zp (17 * t) (by decide) hs_sh3 ht17_lin) (sh_5_3 0 1 0 0 0 2 2 d0 x1 dt e3 e3s 1 zp v (by decide) hs_sh3 hvA_lin) (sh_5_3 63 86 172 86 10 258 344 d0 x1 dt e3 e3s 1 zp (17 * w) (by decide) hs_sh3 hw17_lin)
          refine ⟨?_, ?_⟩
          · have h1 : (0 : Int) < 83521 * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) := by
              simp only [natCast_mul_eq] at hc1 ⊢; grind
            exact int_lt_unscale 83521 (by decide) 0 _ h1
          · have h1 : (24137569 : Int) * 0 ≤ 24137569 * (12 * (Mt1 : Int) * M * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) -
                v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s))) := by
              rw [← hWRdt_i] at ⊢; simp only [natCast_mul_eq] at hc2 ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1
        · have hszp : 3 ≤ zp := regimeA_sh4_zp _k d0 x1 dt e3 zp _h17k hsd0 hsx1 hsdt hse3
          let zps := zp - 3
          have hs_sh4 : zp = zps + 3 := (Nat.sub_add_cancel hszp).symm
          have hc1 := cert_A_sh4_ga_loR d0 x1 dt e3 zps (17 * M0) (17 * dm) (17 * s) (17 * sMA) (17 * t) (17 * w) (sh_5_4 24 19 55 19 3 74 83 d0 x1 dt e3 zp zps 3 (17 * M0) (by decide) hs_sh4 hM0_17_lin) (sh_5_4 40 43 86 43 5 129 144 d0 x1 dt e3 zp zps 3 (17 * dm) (by decide) hs_sh4 hdm17_lin) (sh_5_4 24 36 55 19 3 108 117 d0 x1 dt e3 zp zps 3 (17 * s) (by decide) hs_sh4 hs17_lin) (sh_5_4 48 55 110 38 6 182 200 d0 x1 dt e3 zp zps 3 (17 * sMA) (by decide) hs_sh4 hsMA17_lin) (sh_5_4 16 24 31 24 2 72 78 d0 x1 dt e3 zp zps 3 (17 * t) (by decide) hs_sh4 ht17_lin) (sh_5_4 63 86 172 86 10 258 288 d0 x1 dt e3 zp zps 3 (17 * w) (by decide) hs_sh4 hw17_lin)
          have hc2 := cert_A_sh4_ha_loR d0 x1 dt e3 zps (17 * M) (17 * M0) (17 * Mt1) WRdt (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) (sh_5_4 23 43 86 43 5 129 144 d0 x1 dt e3 zp zps 3 (17 * M) (by decide) hs_sh4 hM17_lin) (sh_5_4 24 19 55 19 3 74 83 d0 x1 dt e3 zp zps 3 (17 * M0) (by decide) hs_sh4 hM0_17_lin) (sh_5_4 7 19 55 19 3 74 83 d0 x1 dt e3 zp zps 3 (17 * Mt1) (by decide) hs_sh4 hMt1_17_lin) (sh_5_4 0 1 4 4 1 8 11 d0 x1 dt e3 zp zps 3 WRdt (by decide) hs_sh4 hWRdt_lin) (sh_5_4 40 43 86 43 5 129 144 d0 x1 dt e3 zp zps 3 (17 * dm) (by decide) hs_sh4 hdm17_lin) (sh_5_4 24 36 55 19 3 108 117 d0 x1 dt e3 zp zps 3 (17 * s) (by decide) hs_sh4 hs17_lin) (sh_5_4 48 55 110 38 6 182 200 d0 x1 dt e3 zp zps 3 (17 * sMA) (by decide) hs_sh4 hsMA17_lin) (sh_5_4 16 24 31 24 2 72 78 d0 x1 dt e3 zp zps 3 (17 * t) (by decide) hs_sh4 ht17_lin) (sh_5_4 0 1 0 0 0 2 2 d0 x1 dt e3 zp zps 3 v (by decide) hs_sh4 hvA_lin) (sh_5_4 63 86 172 86 10 258 288 d0 x1 dt e3 zp zps 3 (17 * w) (by decide) hs_sh4 hw17_lin)
          refine ⟨?_, ?_⟩
          · have h1 : (0 : Int) < 83521 * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) := by
              simp only [natCast_mul_eq] at hc1 ⊢; grind
            exact int_lt_unscale 83521 (by decide) 0 _ h1
          · have h1 : (24137569 : Int) * 0 ≤ 24137569 * (12 * (Mt1 : Int) * M * (((M0 : Int) * w - s * dm) * (t * sMA) - M0 * w * (2 * s)) -
                v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s))) := by
              rw [← hWRdt_i] at ⊢; simp only [natCast_mul_eq] at hc2 ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1

theorem case3_43_4_regimeA_BrR
    (k d0 x1 dt e3 zp t s M w dm r j _r' s' α v Mt1 M0 sMA tmS17 WR dt3 WRdt D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (h17k : 17 * k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36)
    (ht17_lin : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = 17 * t)
    (hs17_lin : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = 17 * s)
    (hM17_lin : 23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * M)
    (hdm17_lin : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * dm)
    (hw17_lin : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = 17 * w)
    (hMt1_17_lin : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * Mt1)
    (hM0_17_lin : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * M0)
    (hsMA17_lin : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = 17 * sMA)
    (hvA_lin : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (hr1_lin : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r - 1)
    (hWR_lin : 0 * d0 + 1 * x1 + 0 * dt + 4 * e3 + 1 * zp + 2 = WR)
    (hWRdt_lin : 0 * d0 + 1 * x1 + 4 * dt + 4 * e3 + 1 * zp + 8 = WRdt)
    (htmS17_lin : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS17)
    (_hdtu_lin : 0 * d0 + 0 * x1 + 1 * dt + 0 * e3 + 0 * zp + 0 = dt)
    (htmS17 : 17 * (t - 1) = tmS17) (hWRdt : WRdt = WR + 2 * dt3) (hU_eq : U_gap = v)
    (hts' : t * s' ≤ s * j) (hj2 : 2 ≤ j) (hjt : j ≤ t) (ht2 : 2 ≤ t)
    (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'_M0α : s' = M0 + α) (hs_M0v : s = M0 + v)
    (hsMA : sMA = s + M0) (hdm_ge_d0 : d0 ≤ dm) (hdt_lt : 2 * dt < dt3)
    (hr_pos : 1 ≤ r) (hs'pos : 1 ≤ s') (_hwpos : 1 ≤ w) (hMpos : 1 ≤ M) (_hM0pos : 1 ≤ M0)
    (hs_pos : 1 ≤ s) (hMt1_pos : 1 ≤ Mt1) (hD_pos : 0 < D) (_hw_jdm : w ≤ j * dm)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D)
    (hD1t_pos : (1 : Int) ≤ w * t - w) (hS1t_pos : (1 : Int) ≤ 2 * dm * t - w)
    (hbqt_pos : (1 : Int) ≤ ((dm : Int) * dm - w * (r - 1)) * t - (dm * w - w * (r - 1)))
    (htailt : ((w : Int) * t - w) * v ≤ (s : Int) * (2 * dm * t - w))
    (hD1_cast : (D : Int) = (j : Int) * (w * j - w))
    (hS1_cast : (S_num : Int) = (s' : Int) * (2 * dm * j - w))
    (hB0_Q0_ge : (s' : Int) * j * (((dm : Int) * dm - w * (r - 1)) * j - (dm * w - w * (r - 1))) ≤ (lhs0_num : Int) - (Q0 : Int) * D)
    (h_baR_eq : (s : Int) * ((lhs0_num : Int) - Qa * D) = (s' : Int) * j * (M * (((M0 : Int) * w - s * dm) * j - M0 * w)) + (D : Int) * M0 * (v - α) * (dm - d0))
    (hBrR : v ≤ 2 * α) :
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := w * t - w
  let S1_t : Int := 2 * dm * t - w
  let bq_t : Int := ((dm : Int) * dm - w * (r - 1)) * t - (dm * w - w * (r - 1))
  let D1 : Int := w * j - w
  let S1 : Int := 2 * dm * j - w
  let bq : Int := ((dm : Int) * dm - w * (r - 1)) * j - (dm * w - w * (r - 1))
  let ga_R : Int := ((M0 : Int) * w - s * dm) * j - M0 * w
  have hs'2_ge : sMA ≤ 2 * s' := by
    rw [hsMA, hs_M0v, hs'_M0α, Nat.add_right_comm, Nat.mul_add, Nat.two_mul M0]
    exact Nat.add_le_add_left hBrR (M0 + M0)
  have hjlo : t * sMA ≤ 2 * s * j := by
    have h1 := Nat.mul_le_mul_left t hs'2_ge
    have h2 := Nat.mul_le_mul_left 2 hts'
    grind
  have hαs_le : α * s ≤ v * s' := by
    have hid : (v : Int) * s' - α * s = M0 * (v - α) := by
      rw [hs'_M0α, hs_M0v]; simp only [natCast_add_eq]; grind
    have hnn : (0 : Int) ≤ M0 * ((v : Int) - α) :=
      Int.mul_nonneg (Int.natCast_nonneg M0) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact Int.sub_nonneg.mp (hid ▸ hnn))
  have hsMA_2s' : sMA ≤ 2 * s' := hs'2_ge
  have hD1lo : (1 : Int) ≤ w * (t * sMA) - w * (2 * s) := by
    have hc := cert_A_BrR_D1 d0 x1 dt e3 zp (17 * s) (17 * sMA) (17 * t) (17 * w) hs17_lin hsMA17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 4913 * ((w : Int) * (t * sMA) - w * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hS1lo : (1 : Int) ≤ 2 * dm * (t * sMA) - w * (2 * s) := by
    have hc := cert_A_BrR_S1 d0 x1 dt e3 zp (17 * dm) (17 * s) (17 * sMA) (17 * t) (17 * w) hdm17_lin hs17_lin hsMA17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 4913 * (2 * (dm : Int) * (t * sMA) - w * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hbqlo : (1 : Int) ≤ ((dm : Int) * dm - w * (r - 1)) * (t * sMA) - (dm * w - w * (r - 1)) * (2 * s) := by
    have hc := cert_A_BrR_bqlo d0 x1 dt e3 zp (17 * dm) (r - 1) (17 * s) (17 * sMA) (17 * t) (17 * w) hdm17_lin hr1_lin hs17_lin hsMA17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 83521 * (((dm : Int) * dm - w * (r - 1)) * (t * sMA) - (dm * w - w * (r - 1)) * (2 * s)) := by
      rw [Int.ofNat_sub hr_pos] at hc; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have htaillo : 0 ≤ (s : Int) * (2 * dm * (t * sMA) - w * (2 * s)) - (w * (t * sMA) - w * (2 * s)) * v := by
    have hc := cert_A_BrR_taillo d0 x1 dt e3 zp (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) hdm17_lin hs17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    have h1 : (83521 : Int) * 0 ≤ 83521 * ((s : Int) * (2 * dm * (t * sMA) - w * (2 * s)) - (w * (t * sMA) - w * (2 * s)) * v) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 83521 (by decide) 0 _ h1
  have hgt : 0 ≤ (s : Int) * S1_t * WR - v * (6 * t * D1_t - 2 * sMA * S1_t) := by
    have hc := cert_A_BrR_gt d0 x1 dt e3 zp WR (17 * dm) (17 * s) (17 * sMA) (17 * t) tmS17 v (17 * w) hWR_lin hdm17_lin hs17_lin hsMA17_lin ht17_lin htmS17_lin hvA_lin hw17_lin
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - v * (6 * t * D1_t - 2 * sMA * S1_t)) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; dsimp only [S1_t, D1_t]; grind
    exact int_unscale 4913 (by decide) 0 _ h1
  have hglo : 0 ≤ (2 * (s : Int)) * s * (2 * dm * (t * sMA) - w * (2 * s)) * WR -
      v * (6 * (t * sMA) * (w * (t * sMA) - w * (2 * s)) - 2 * (2 * (s : Int)) * sMA * (2 * dm * (t * sMA) - w * (2 * s))) := by
    have hc := cert_A_BrR_glo d0 x1 dt e3 zp WR (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) hWR_lin hdm17_lin hs17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * (2 * dm * (t * sMA) - w * (2 * s)) * WR -
        v * (6 * (t * sMA) * (w * (t * sMA) - w * (2 * s)) - 2 * (2 * (s : Int)) * sMA * (2 * dm * (t * sMA) - w * (2 * s)))) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqt : 0 ≤ 12 * (s : Int) * Mt1 * bq_t - v * v * (WR + 2 * dt3) * D1_t := by
    have hc := cert_A_BrR_hqt d0 x1 dt e3 zp (17 * Mt1) WRdt (17 * dm) (r - 1) (17 * s) (17 * t) tmS17 v (17 * w) hMt1_17_lin hWRdt_lin hdm17_lin hr1_lin hs17_lin ht17_lin htmS17_lin hvA_lin hw17_lin
    rw [← htmS17, hWRdt] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (12 * (s : Int) * Mt1 * bq_t - v * v * (WR + 2 * dt3) * D1_t) := by
      rw [Int.ofNat_sub hr_pos] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc
      dsimp only [bq_t, D1_t]; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqlo : 0 ≤ 12 * (s : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * (t * sMA) - (dm * w - w * (r - 1)) * (2 * s)) -
      v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s)) := by
    have hc := cert_A_BrR_hqlo d0 x1 dt e3 zp (17 * Mt1) WRdt (17 * dm) (r - 1) (17 * s) (17 * sMA) (17 * t) v (17 * w) hMt1_17_lin hWRdt_lin hdm17_lin hr1_lin hs17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    rw [hWRdt] at hc
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (12 * (s : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * (t * sMA) - (dm * w - w * (r - 1)) * (2 * s)) -
        v * v * (WR + 2 * dt3) * (w * (t * sMA) - w * (2 * s))) := by
      rw [Int.ofNat_sub hr_pos] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  have hgat : 1 ≤ ((M0 : Int) * w - s * dm) * t - M0 * w := by
    have hc := cert_A_BrR_ga_t d0 x1 dt e3 zp (17 * M0) (17 * dm) (17 * s) (17 * t) (17 * w) hM0_17_lin hdm17_lin hs17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 4913 * (((M0 : Int) * w - s * dm) * t - M0 * w) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hhat : 0 ≤ 12 * (Mt1 : Int) * (M * (((M0 : Int) * w - s * dm) * t - M0 * w)) -
      v * v * (WR + 2 * dt3) * D1_t := by
    have hc := cert_A_BrR_ha_t d0 x1 dt e3 zp (17 * M) (17 * M0) (17 * Mt1) WRdt (17 * dm) (17 * s) (17 * t) tmS17 v (17 * w) hM17_lin hM0_17_lin hMt1_17_lin hWRdt_lin hdm17_lin hs17_lin ht17_lin htmS17_lin hvA_lin hw17_lin
    rw [← htmS17, hWRdt] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (12 * (Mt1 : Int) * M * (((M0 : Int) * w - s * dm) * t - M0 * w) -
        v * v * (WR + 2 * dt3) * D1_t) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; dsimp only [D1_t]; grind
    have h2 := int_unscale 1419857 (by decide) 0 _ h1
    grind
  have hgalo_ha := case3_43_4_regimeA_BrR_sh_certs k d0 x1 dt e3 zp t s M dm w Mt1 M0 sMA v WR WRdt dt3
    h17k ht17_lin hs17_lin hM17_lin hdm17_lin hw17_lin hMt1_17_lin hM0_17_lin hsMA17_lin hvA_lin hWRdt_lin hWRdt
  have hjd_pos : (0 : Int) < 2 * s := Int.mul_pos (by decide) (Int.ofNat_lt.mpr hs_pos)
  have hjlo_i : (t : Int) * sMA ≤ j * (2 * s) := by
    have := Int.ofNat_le.mpr hjlo; simp only [natCast_mul_eq] at this; grind
  have hjt_i : (j : Int) ≤ t := Int.ofNat_le.mpr hjt
  have hD1_ge : (1 : Int) ≤ D1 := by
    have h := linear_pos_interp w w (t * sMA) (2 * s) t j hjd_pos hjlo_i hjt_i (by grind) (by exact hD1t_pos)
    dsimp only [D1]; grind
  have hS1_ge : (1 : Int) ≤ S1 := by
    have h := linear_pos_interp (2 * dm) w (t * sMA) (2 * s) t j hjd_pos hjlo_i hjt_i (by grind) (by exact hS1t_pos)
    dsimp only [S1]; grind
  have hS_pos : 0 < S_num := by
    have h1 : (0 : Int) < S_num := by rw [hS1_cast]; exact Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.lt_of_lt_of_le (by decide) hS1_ge)
    exact Int.ofNat_lt.mp h1
  have htail_j : D1 * v ≤ (s : Int) * S1 := by
    have h := linear_nonneg_interp (2 * (s : Int) * dm - w * v) ((s : Int) * w - w * v) (t * sMA) (2 * s) t j
      hjd_pos hjlo_i hjt_i (by grind) (by grind)
    dsimp only [S1, D1]; exact Int.sub_nonneg.mp (by grind)
  have hDa_Sj : D * α ≤ S_num * j := by
    have h2 : (D1 : Int) * (v * α) ≤ (s * α) * S1 := by
      have := Int.mul_le_mul_of_nonneg_left htail_j (Int.natCast_nonneg α); grind
    have h3 : (s * α : Int) ≤ v * s' := by
      have := Int.ofNat_le.mpr hαs_le; simp only [natCast_mul_eq] at this ⊢; grind
    have h4 : (s * α : Int) * S1 ≤ (v * s') * S1 := Int.mul_le_mul_of_nonneg_right h3 (Int.le_trans (by decide) hS1_ge)
    have h5 : (v : Int) * (D1 * α) ≤ v * (s' * S1) := by grind
    have hv_p : (0 : Int) < v := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hα_pos hα_le_v)
    have h6 := int_unscale v hv_p (D1 * α) (s' * S1) h5
    have h6m := Int.mul_le_mul_of_nonneg_left h6 (Int.natCast_nonneg j)
    have h7 : (D : Int) * α ≤ (S_num : Int) * j := by rw [hD1_cast, hS1_cast]; grind
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h7)
  have hbq_ge : (1 : Int) ≤ bq := by
    have h := linear_pos_interp ((dm : Int) * dm - w * (r - 1)) ((dm : Int) * w - w * (r - 1))
      (t * sMA) (2 * s) t j hjd_pos hjlo_i hjt_i (by grind) (by exact hbqt_pos)
    dsimp only [bq]; grind
  have hga_ge : (1 : Int) ≤ ga_R := by
    have h := linear_pos_interp ((M0 : Int) * w - s * dm) ((M0 : Int) * w)
      (t * sMA) (2 * s) t j hjd_pos hjlo_i hjt_i (by grind) (by grind)
    dsimp only [ga_R]; grind
  have hQ0_lt : Q0 * D < lhs0_num := by
    have h1 : (0 : Int) < (s' : Int) * j * bq := Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hj2))) (Int.lt_of_lt_of_le (by decide) hbq_ge)
    have hdiff : (0 : Int) < (lhs0_num : Int) - Q0 * D := Int.lt_of_lt_of_le h1 hB0_Q0_ge
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp hdiff)
  have hQa_lt : Qa * D < lhs0_num := by
    have h1 : (0 : Int) < (s' : Int) * j * (M * ga_R) :=
      Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hj2))) (Int.mul_pos (Int.ofNat_lt.mpr hMpos) (Int.lt_of_lt_of_le (by decide) hga_ge))
    have h2 : (0 : Int) ≤ (D : Int) * M0 * (v - α) * (dm - d0) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg M0)) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdm_ge_d0))
    have h3 : (0 : Int) < (s : Int) * ((lhs0_num : Int) - Qa * D) := by rw [h_baR_eq]; exact Int.add_pos_of_pos_of_nonneg h1 h2
    have h4 := int_lt_unscale s (Int.ofNat_lt.mpr hs_pos) 0 ((lhs0_num : Int) - Qa * D) (by grind)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp h4)
  have hmax_lt : max Q0 Qa * D < lhs0_num := by
    by_cases hm : Q0 ≤ Qa
    · rw [Nat.max_eq_right hm]; exact hQa_lt
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)]; exact hQ0_lt
  refine ⟨hS_pos, hDa_Sj, hmax_lt, ?_⟩
  have hj_i : (0 : Int) < j := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hj2)
  have hα_i : (0 : Int) < α := Int.ofNat_lt.mpr hα_pos
  have hs'_i : (0 : Int) < s' := Int.ofNat_lt.mpr hs'pos
  have hv_i : (0 : Int) < v := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hU_i : (0 : Int) < U_gap := by rw [hU_eq]; exact hv_i
  have hs_i : (0 : Int) < s := Int.ofNat_lt.mpr hs_pos
  have hsMA_i : (0 : Int) < sMA := by rw [hsMA, natCast_add_eq]; exact Int.add_pos_of_pos_of_nonneg hs_i (Int.natCast_nonneg M0)
  have hMt1_i : (1 : Int) ≤ Mt1 := Int.ofNat_le.mpr hMt1_pos
  have hWR_nn : (0 : Int) ≤ WR := Int.natCast_nonneg WR
  have hw_nn : (0 : Int) ≤ 6 * (1 : Int) * v * w := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hv_i)) (Int.natCast_nonneg w)
  have hD_i : (0 : Int) < D := Int.ofNat_lt.mpr hD_pos
  have hS_i : (0 : Int) < S_num := Int.ofNat_lt.mpr hS_pos
  have hZp_le_i : (sMA : Int) ≤ 2 * s' := Int.ofNat_le.mpr hsMA_2s'
  have hs'r_i : (α : Int) * s ≤ v * s' := by
    have := Int.ofNat_le.mpr hαs_le; simp only [natCast_mul_eq] at this; exact this
  have hdt_i : (2 : Int) * dt < dt3 := by
    have := Int.ofNat_lt.mpr hdt_lt; simp only [natCast_mul_eq] at this; exact this
  have hgt' : 0 ≤ (s : Int) * (2 * (dm : Int) * t - w) * WR - 1 * v * (6 * t * ((w : Int) * t - w) - 2 * sMA * (2 * dm * t - w)) := by
    dsimp only [S1_t, D1_t] at hgt; grind
  have hhqt' : 0 ≤ 12 * 1 * (s : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * t - (dm * w - w * (r - 1))) -
      1 * U_gap * v * (WR + 2 * 1 * dt3) * ((w : Int) * t - w) := by
    dsimp only [bq_t, D1_t] at hhqt; rw [hU_eq]; grind
  have hhqlo' : 0 ≤ 12 * 1 * (s : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * (t * sMA) - (dm * w - w * (r - 1)) * (2 * s)) -
      1 * U_gap * v * (WR + 2 * 1 * dt3) * (w * (t * sMA) - w * (2 * s)) := by
    rw [hU_eq]; grind
  have hhat_s : 0 ≤ 12 * 1 * (s : Int) * Mt1 * ((M * ((M0 : Int) * w - s * dm)) * t - M * (M0 * w)) -
      (s : Int) * U_gap * v * (WR + 2 * 1 * dt3) * ((w : Int) * t - w) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hhat (Int.natCast_nonneg s)
    dsimp only [D1_t] at h1; rw [hU_eq]; grind
  have hhalo_s : 0 ≤ 12 * 1 * (s : Int) * Mt1 * ((M * ((M0 : Int) * w - s * dm)) * (t * sMA) - M * (M0 * w) * (2 * s)) -
      (s : Int) * U_gap * v * (WR + 2 * 1 * dt3) * (w * (t * sMA) - w * (2 * s)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hgalo_ha.2 (Int.natCast_nonneg s)
    rw [hU_eq]; grind
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    have h4D_6D : 4 * D * S_num ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (2 * D) (Nat.le_of_lt hlow); grind
    simp only [natCast_add_eq, natCast_mul_eq, Int.ofNat_sub h4D_6D]
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * (M * ga_R) ≤ (s : Int) * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * M0 * (v - α) * (dm - d0) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg M0)) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdm_ge_d0))
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := h_baR_eq; grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t (t * sMA) (2 * s) w w (2 * dm) w
        (M * ((M0 : Int) * w - s * dm)) (M * (M0 * w)) 1 s sMA WR Mt1 U_gap v dt3 s' α dt s (M * ga_R)
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hs_i hMt1_i hs_i hw_nn hWR_nn
        hD1_cast hS1_cast hD_i hS_i hZp_le_i hs'r_i hBdef (by dsimp only [ga_R]; grind)
        (Int.mul_nonneg (Int.natCast_nonneg M) (Int.le_trans (by decide) hga_ge))
        hgt' (by grind) hhat_s hhalo_s hdt_i
      grind
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t (t * sMA) (2 * s) w w (2 * dm) w
        ((dm : Int) * dm - w * (r - 1)) ((dm : Int) * w - w * (r - 1)) 1 s sMA WR Mt1 U_gap v dt3 s' α dt 1 bq
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hs_i hMt1_i (by decide) hw_nn hWR_nn
        hD1_cast hS1_cast hD_i hS_i hZp_le_i hs'r_i hBdef rfl
        (Int.le_trans (by decide) hbq_ge) hgt' (by grind) hhqt' hhqlo' hdt_i
      grind
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    simp only [natCast_mul_eq]
    have h3D_2S : 3 * (D : Int) ≤ 2 * S_num := by
      have := Int.ofNat_le.mpr (Nat.le_of_not_lt hlow); simp only [natCast_mul_eq] at this; exact this
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * (M * ga_R) ≤ (s : Int) * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * M0 * (v - α) * (dm - d0) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg M0)) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdm_ge_d0))
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := h_baR_eq; grind)
      have hbridge := case3_highS_of_h D S_num B0_num j t (t * sMA) (2 * s) w w
        (M * ((M0 : Int) * w - s * dm)) (M * (M0 * w)) 1 s WR Mt1 U_gap v dt3 s' α dt s (M * ga_R)
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hMt1_i hs_i hWR_nn hD1_cast
        hD_i hS_i (Int.mul_nonneg (Int.natCast_nonneg M) (Int.le_trans (by decide) hga_ge)) h3D_2S hs'r_i hBdef (by dsimp only [ga_R]; grind)
        hhat_s hhalo_s hdt_i
      grind
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      exact case3_highS_of_h D S_num B0_num j t (t * sMA) (2 * s) w w
        ((dm : Int) * dm - w * (r - 1)) ((dm : Int) * w - w * (r - 1)) 1 s WR Mt1 U_gap v dt3 s' α dt 1 bq
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hMt1_i (by decide) hWR_nn hD1_cast
        hD_i hS_i (Int.le_trans (by decide) hbq_ge) h3D_2S hs'r_i hBdef rfl
        hhqt' hhqlo' hdt_i
theorem case3_43_4_regimeA_BrL
    (d0 x1 dt e3 zp t s M w dm r j _r' s' α v Mt1 M0 Y sMA tmS17 WL dt3 WLdt D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (ht17_lin : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = 17 * t)
    (hs17_lin : 24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = 17 * s)
    (hdm17_lin : 40 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * dm)
    (hw17_lin : 63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = 17 * w)
    (hMt1_17_lin : 7 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * Mt1)
    (hM0_17_lin : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * M0)
    (hY17_lin : 24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 91 = 17 * Y)
    (hsMA17_lin : 48 * d0 + 55 * x1 + 110 * dt + 38 * e3 + 6 * zp + 182 = 17 * sMA)
    (hvA_lin : 0 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (hr1_lin : 1 * d0 + 1 * x1 + 0 * dt + 0 * e3 + 0 * zp + 2 = r - 1)
    (hWL_lin : 4 * d0 + 3 * x1 + 0 * dt + 6 * e3 + 2 * zp + 26 = WL)
    (hWLdt_lin : 4 * d0 + 3 * x1 + 8 * dt + 6 * e3 + 2 * zp + 38 = WLdt)
    (htmS17_lin : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS17)
    (hd0u_lin : 1 * d0 + 0 * x1 + 0 * dt + 0 * e3 + 0 * zp + 0 = d0)
    (_hdtu_lin : 0 * d0 + 0 * x1 + 1 * dt + 0 * e3 + 0 * zp + 0 = dt)
    (htmS17 : 17 * (t - 1) = tmS17) (hWLdt : WLdt = WL + 4 * dt3) (hU_eq : U_gap = v)
    (hts' : t * s' ≤ s * j) (hj2 : 2 ≤ j) (hjt : j ≤ t) (ht2 : 2 ≤ t)
    (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'_M0α : s' = M0 + α) (hs_M0v : s = M0 + v)
    (hY : Y = M0 + 1) (hsMA : sMA = s + M0) (hdm_ge_d0 : d0 ≤ dm) (hdt_lt : 2 * dt < dt3)
    (hr_pos : 1 ≤ r) (hs'pos : 1 ≤ s') (_hwpos : 1 ≤ w) (_hMpos : 1 ≤ M) (_hM0pos : 1 ≤ M0)
    (hs_pos : 1 ≤ s) (hMt1_pos : 1 ≤ Mt1) (hsMA_pos : 0 < sMA) (hD_pos : 0 < D) (_hw_jdm : w ≤ j * dm)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D)
    (hD1t_pos : (1 : Int) ≤ w * t - w) (hS1t_pos : (1 : Int) ≤ 2 * dm * t - w)
    (hbqt_pos : (1 : Int) ≤ ((dm : Int) * dm - w * (r - 1)) * t - (dm * w - w * (r - 1)))
    (htailt : ((w : Int) * t - w) * v ≤ (s : Int) * (2 * dm * t - w))
    (hD1_cast : (D : Int) = (j : Int) * (w * j - w))
    (hS1_cast : (S_num : Int) = (s' : Int) * (2 * dm * j - w))
    (hB0_Q0_ge : (s' : Int) * j * (((dm : Int) * dm - w * (r - 1)) * j - (dm * w - w * (r - 1))) ≤ (lhs0_num : Int) - (Q0 : Int) * D)
    (h_baL_eq : (sMA : Int) * ((lhs0_num : Int) - Qa * D) = (s' : Int) * j * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * j - ((sMA : Int) * dm * w - (v * dm + 2 * M0 * d0) * w)) + (D : Int) * M0 * (v - 2 * α) * (dm - d0))
    (hBrL : ¬(v ≤ 2 * α)) :
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := w * t - w
  let S1_t : Int := 2 * dm * t - w
  let bq_t : Int := ((dm : Int) * dm - w * (r - 1)) * t - (dm * w - w * (r - 1))
  let D1 : Int := w * j - w
  let S1 : Int := 2 * dm * j - w
  let bq : Int := ((dm : Int) * dm - w * (r - 1)) * j - (dm * w - w * (r - 1))
  let ba_L : Int := ((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * j - ((sMA : Int) * dm * w - (v * dm + 2 * M0 * d0) * w)
  have h2α_le : 2 * α ≤ v := Nat.le_of_lt (Nat.lt_of_not_ge hBrL)
  have hY_le_s' : Y ≤ s' := by rw [hY, hs'_M0α]; exact Nat.add_le_add_left hα_pos M0
  have hαsMA_le : α * sMA ≤ v * s' := by
    have hid : (v : Int) * s' - α * sMA = M0 * (v - 2 * α) := by
      rw [hsMA, hs'_M0α, hs_M0v]; simp only [natCast_add_eq]; grind
    have hnn : (0 : Int) ≤ M0 * ((v : Int) - 2 * α) :=
      Int.mul_nonneg (Int.natCast_nonneg M0) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr h2α_le))
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact Int.sub_nonneg.mp (hid ▸ hnn))
  have h2M0_2s' : 2 * M0 ≤ 2 * s' := by
    rw [hs'_M0α]; exact Nat.mul_le_mul_left 2 (Nat.le_add_right M0 α)
  have hjlo : t * Y ≤ s * j := Nat.le_trans (Nat.mul_le_mul_left t hY_le_s') hts'
  have hD1lo : (1 : Int) ≤ w * (t * Y) - w * s := by
    have hc := cert_A_BrL_D1 d0 x1 dt e3 zp (17 * Y) (17 * s) (17 * t) (17 * w) hY17_lin hs17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 4913 * ((w : Int) * (t * Y) - w * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hS1lo : (1 : Int) ≤ 2 * dm * (t * Y) - w * s := by
    have hc := cert_A_BrL_S1 d0 x1 dt e3 zp (17 * Y) (17 * dm) (17 * s) (17 * t) (17 * w) hY17_lin hdm17_lin hs17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 4913 * (2 * (dm : Int) * (t * Y) - w * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hbqlo : (1 : Int) ≤ ((dm : Int) * dm - w * (r - 1)) * (t * Y) - (dm * w - w * (r - 1)) * s := by
    have hc := cert_A_BrL_bqlo d0 x1 dt e3 zp (17 * Y) (17 * dm) (r - 1) (17 * s) (17 * t) (17 * w) hY17_lin hdm17_lin hr1_lin hs17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 83521 * (((dm : Int) * dm - w * (r - 1)) * (t * Y) - (dm * w - w * (r - 1)) * s) := by
      rw [Int.ofNat_sub hr_pos] at hc; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have htaillo : 0 ≤ (s : Int) * (2 * dm * (t * Y) - w * s) - (w * (t * Y) - w * s) * v := by
    have hc := cert_A_BrL_taillo d0 x1 dt e3 zp (17 * Y) (17 * dm) (17 * s) (17 * t) v (17 * w) hY17_lin hdm17_lin hs17_lin ht17_lin hvA_lin hw17_lin
    have h1 : (83521 : Int) * 0 ≤ 83521 * ((s : Int) * (2 * dm * (t * Y) - w * s) - (w * (t * Y) - w * s) * v) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 83521 (by decide) 0 _ h1
  have hgt : 0 ≤ (sMA : Int) * S1_t * WL - 2 * v * (6 * t * D1_t - 2 * (2 * M0) * S1_t) := by
    have hc := cert_A_BrL_gt d0 x1 dt e3 zp (17 * M0) WL (17 * dm) (17 * sMA) (17 * t) tmS17 v (17 * w) hM0_17_lin hWL_lin hdm17_lin hsMA17_lin ht17_lin htmS17_lin hvA_lin hw17_lin
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((sMA : Int) * S1_t * WL - 2 * v * (6 * t * D1_t - 2 * (2 * M0) * S1_t)) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; dsimp only [S1_t, D1_t]; grind
    exact int_unscale 4913 (by decide) 0 _ h1
  have hglo : 0 ≤ (s : Int) * sMA * (2 * dm * (t * Y) - w * s) * WL -
      2 * v * (6 * (t * Y) * (w * (t * Y) - w * s) - 2 * (s : Int) * (2 * M0) * (2 * dm * (t * Y) - w * s)) := by
    have hc := cert_A_BrL_glo d0 x1 dt e3 zp (17 * M0) WL (17 * Y) (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) hM0_17_lin hWL_lin hY17_lin hdm17_lin hs17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((s : Int) * sMA * (2 * dm * (t * Y) - w * s) * WL -
        2 * v * (6 * (t * Y) * (w * (t * Y) - w * s) - 2 * (s : Int) * (2 * M0) * (2 * dm * (t * Y) - w * s))) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqt : 0 ≤ 24 * (sMA : Int) * Mt1 * bq_t - v * v * (WL + 4 * dt3) * D1_t := by
    have hc := cert_A_BrL_hqt d0 x1 dt e3 zp (17 * Mt1) WLdt (17 * dm) (r - 1) (17 * sMA) (17 * t) tmS17 v (17 * w) hMt1_17_lin hWLdt_lin hdm17_lin hr1_lin hsMA17_lin ht17_lin htmS17_lin hvA_lin hw17_lin
    rw [← htmS17, hWLdt] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (24 * (sMA : Int) * Mt1 * bq_t - v * v * (WL + 4 * dt3) * D1_t) := by
      rw [Int.ofNat_sub hr_pos] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc
      dsimp only [bq_t, D1_t]; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqlo : 0 ≤ 24 * (sMA : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * (t * Y) - (dm * w - w * (r - 1)) * s) -
      v * v * (WL + 4 * dt3) * (w * (t * Y) - w * s) := by
    have hc := cert_A_BrL_hqlo d0 x1 dt e3 zp (17 * Mt1) WLdt (17 * Y) (17 * dm) (r - 1) (17 * s) (17 * sMA) (17 * t) v (17 * w) hMt1_17_lin hWLdt_lin hY17_lin hdm17_lin hr1_lin hs17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    rw [hWLdt] at hc
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (24 * (sMA : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * (t * Y) - (dm * w - w * (r - 1)) * s) -
        v * v * (WL + 4 * dt3) * (w * (t * Y) - w * s)) := by
      rw [Int.ofNat_sub hr_pos] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  have hbaLt : (1 : Int) ≤ ((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * t -
      (sMA * dm * w - (v * dm + 2 * M0 * d0) * w) := by
    have hc := cert_A_BrL_baLt d0 x1 dt e3 zp (17 * M0) d0 (17 * dm) (17 * sMA) (17 * t) v (17 * w) hM0_17_lin hd0u_lin hdm17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    have h1 : (0 : Int) < 83521 * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * t -
        (sMA * dm * w - (v * dm + 2 * M0 * d0) * w)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have hbaLlo : (1 : Int) ≤ ((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * (t * Y) -
      (sMA * dm * w - (v * dm + 2 * M0 * d0) * w) * s := by
    have hc := cert_A_BrL_baLlo d0 x1 dt e3 zp (17 * M0) (17 * Y) d0 (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) hM0_17_lin hY17_lin hd0u_lin hdm17_lin hs17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    have h1 : (0 : Int) < 1419857 * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * (t * Y) -
        (sMA * dm * w - (v * dm + 2 * M0 * d0) * w) * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 1419857 (by decide) 0 _ h1
  have hhaLt : 0 ≤ 24 * (Mt1 : Int) * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * t -
      (sMA * dm * w - (v * dm + 2 * M0 * d0) * w)) - v * v * (WL + 4 * dt3) * D1_t := by
    have hc := cert_A_BrL_haLt d0 x1 dt e3 zp (17 * M0) (17 * Mt1) WLdt d0 (17 * dm) (17 * sMA) (17 * t) tmS17 v (17 * w) hM0_17_lin hMt1_17_lin hWLdt_lin hd0u_lin hdm17_lin hsMA17_lin ht17_lin htmS17_lin hvA_lin hw17_lin
    rw [← htmS17, hWLdt] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (24 * (Mt1 : Int) * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * t -
        (sMA * dm * w - (v * dm + 2 * M0 * d0) * w)) - v * v * (WL + 4 * dt3) * D1_t) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; dsimp only [D1_t]; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhaLlo : 0 ≤ 24 * (Mt1 : Int) * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * (t * Y) -
      (sMA * dm * w - (v * dm + 2 * M0 * d0) * w) * s) - v * v * (WL + 4 * dt3) * (w * (t * Y) - w * s) := by
    have hc := cert_A_BrL_haLlo d0 x1 dt e3 zp (17 * M0) (17 * Mt1) WLdt (17 * Y) d0 (17 * dm) (17 * s) (17 * sMA) (17 * t) v (17 * w) hM0_17_lin hMt1_17_lin hWLdt_lin hY17_lin hd0u_lin hdm17_lin hs17_lin hsMA17_lin ht17_lin hvA_lin hw17_lin
    rw [hWLdt] at hc
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (24 * (Mt1 : Int) * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * (t * Y) -
        (sMA * dm * w - (v * dm + 2 * M0 * d0) * w) * s) - v * v * (WL + 4 * dt3) * (w * (t * Y) - w * s)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  have hjd_pos : (0 : Int) < s := Int.ofNat_lt.mpr hs_pos
  have hjlo_i : (t : Int) * Y ≤ j * s := by
    have := Int.ofNat_le.mpr hjlo; simp only [natCast_mul_eq] at this; grind
  have hjt_i : (j : Int) ≤ t := Int.ofNat_le.mpr hjt
  have hD1_ge : (1 : Int) ≤ D1 := by
    have h := linear_pos_interp w w (t * Y) s t j hjd_pos hjlo_i hjt_i (by grind) (by exact hD1t_pos)
    dsimp only [D1]; grind
  have hS1_ge : (1 : Int) ≤ S1 := by
    have h := linear_pos_interp (2 * dm) w (t * Y) s t j hjd_pos hjlo_i hjt_i (by grind) (by exact hS1t_pos)
    dsimp only [S1]; grind
  have hS_pos : 0 < S_num := by
    have h1 : (0 : Int) < S_num := by rw [hS1_cast]; exact Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.lt_of_lt_of_le (by decide) hS1_ge)
    exact Int.ofNat_lt.mp h1
  have htail_j : D1 * v ≤ (s : Int) * S1 := by
    have h := linear_nonneg_interp (2 * (s : Int) * dm - w * v) ((s : Int) * w - w * v) (t * Y) s t j
      hjd_pos hjlo_i hjt_i (by grind) (by grind)
    dsimp only [S1, D1]; exact Int.sub_nonneg.mp (by grind)
  have hDa_Sj : D * α ≤ S_num * j := by
    have h2 : (D1 : Int) * (v * α) ≤ (s * α) * S1 := by
      have := Int.mul_le_mul_of_nonneg_left htail_j (Int.natCast_nonneg α); grind
    have hs_α_le : (s * α : Int) ≤ v * s' := by
      have hid : (v : Int) * s' - α * s = M0 * (v - α) := by
        rw [hs'_M0α, hs_M0v]; simp only [natCast_add_eq]; grind
      have hnn : (0 : Int) ≤ M0 * ((v : Int) - α) := Int.mul_nonneg (Int.natCast_nonneg M0) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
      exact Int.sub_nonneg.mp (by grind)
    have h4 : (s * α : Int) * S1 ≤ (v * s') * S1 := Int.mul_le_mul_of_nonneg_right hs_α_le (Int.le_trans (by decide) hS1_ge)
    have h5 : (v : Int) * (D1 * α) ≤ v * (s' * S1) := by grind
    have hv_p : (0 : Int) < v := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hα_pos hα_le_v)
    have h6 := int_unscale v hv_p (D1 * α) (s' * S1) h5
    have h6m := Int.mul_le_mul_of_nonneg_left h6 (Int.natCast_nonneg j)
    have h7 : (D : Int) * α ≤ (S_num : Int) * j := by rw [hD1_cast, hS1_cast]; grind
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h7)
  have hbq_ge : (1 : Int) ≤ bq := by
    have h := linear_pos_interp ((dm : Int) * dm - w * (r - 1)) ((dm : Int) * w - w * (r - 1))
      (t * Y) s t j hjd_pos hjlo_i hjt_i (by grind) (by exact hbqt_pos)
    dsimp only [bq]; grind
  have hbaL_ge : (1 : Int) ≤ ba_L := by
    have h := linear_pos_interp ((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w)
      ((sMA : Int) * dm * w - (v * dm + 2 * M0 * d0) * w) (t * Y) s t j hjd_pos hjlo_i hjt_i (by grind) (by grind)
    dsimp only [ba_L]; grind
  have hQ0_lt : Q0 * D < lhs0_num := by
    have h1 : (0 : Int) < (s' : Int) * j * bq := Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hj2))) (Int.lt_of_lt_of_le (by decide) hbq_ge)
    have hdiff : (0 : Int) < (lhs0_num : Int) - Q0 * D := Int.lt_of_lt_of_le h1 hB0_Q0_ge
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp hdiff)
  have hQa_lt : Qa * D < lhs0_num := by
    have h1 : (0 : Int) < (s' : Int) * j * ba_L := Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hj2))) (Int.lt_of_lt_of_le (by decide) hbaL_ge)
    have h2 : (0 : Int) ≤ (D : Int) * M0 * (v - 2 * α) * (dm - d0) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg M0)) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr h2α_le))) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdm_ge_d0))
    have h3 : (0 : Int) < (sMA : Int) * ((lhs0_num : Int) - Qa * D) := by rw [h_baL_eq]; exact Int.add_pos_of_pos_of_nonneg h1 h2
    have h4 := int_lt_unscale sMA (Int.ofNat_lt.mpr hsMA_pos) 0 ((lhs0_num : Int) - Qa * D) (by grind)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp h4)
  have hmax_lt : max Q0 Qa * D < lhs0_num := by
    by_cases hm : Q0 ≤ Qa
    · rw [Nat.max_eq_right hm]; exact hQa_lt
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)]; exact hQ0_lt
  refine ⟨hS_pos, hDa_Sj, hmax_lt, ?_⟩
  have hj_i : (0 : Int) < j := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hj2)
  have hα_i : (0 : Int) < α := Int.ofNat_lt.mpr hα_pos
  have hs'_i : (0 : Int) < s' := Int.ofNat_lt.mpr hs'pos
  have hv_i : (0 : Int) < v := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hU_i : (0 : Int) < U_gap := by rw [hU_eq]; exact hv_i
  have hsMA_i : (0 : Int) < sMA := Int.ofNat_lt.mpr hsMA_pos
  have hMt1_i : (1 : Int) ≤ Mt1 := Int.ofNat_le.mpr hMt1_pos
  have hWL_nn : (0 : Int) ≤ WL := Int.natCast_nonneg WL
  have hw_nn : (0 : Int) ≤ 6 * (2 : Int) * v * w := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hv_i)) (Int.natCast_nonneg w)
  have hD_i : (0 : Int) < D := Int.ofNat_lt.mpr hD_pos
  have hS_i : (0 : Int) < S_num := Int.ofNat_lt.mpr hS_pos
  have hZp_le_i : (2 * M0 : Int) ≤ 2 * s' := by
    have := Int.ofNat_le.mpr h2M0_2s'; simp only [natCast_mul_eq] at this; exact this
  have hs'r_i : (α : Int) * sMA ≤ v * s' := by
    have := Int.ofNat_le.mpr hαsMA_le; simp only [natCast_mul_eq] at this; exact this
  have hdt_i : (2 : Int) * dt < dt3 := by
    have := Int.ofNat_lt.mpr hdt_lt; simp only [natCast_mul_eq] at this; exact this
  have hgt' : 0 ≤ (sMA : Int) * (2 * (dm : Int) * t - w) * WL - 2 * v * (6 * t * ((w : Int) * t - w) - 2 * (2 * M0) * (2 * dm * t - w)) := by
    dsimp only [S1_t, D1_t] at hgt; grind
  have hhqt' : 0 ≤ 12 * 2 * (sMA : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * t - (dm * w - w * (r - 1))) -
      1 * U_gap * v * (WL + 2 * 2 * dt3) * ((w : Int) * t - w) := by
    dsimp only [bq_t, D1_t] at hhqt; rw [hU_eq]; grind
  have hhqlo' : 0 ≤ 12 * 2 * (sMA : Int) * Mt1 * (((dm : Int) * dm - w * (r - 1)) * (t * Y) - (dm * w - w * (r - 1)) * s) -
      1 * U_gap * v * (WL + 2 * 2 * dt3) * (w * (t * Y) - w * s) := by
    rw [hU_eq]; grind
  have hhat_s : 0 ≤ 12 * 2 * (sMA : Int) * Mt1 * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * t -
      (sMA * dm * w - (v * dm + 2 * M0 * d0) * w)) - (sMA : Int) * U_gap * v * (WL + 2 * 2 * dt3) * ((w : Int) * t - w) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hhaLt (Int.natCast_nonneg sMA)
    dsimp only [D1_t] at h1; rw [hU_eq]; grind
  have hhalo_s : 0 ≤ 12 * 2 * (sMA : Int) * Mt1 * (((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * (t * Y) -
      (sMA * dm * w - (v * dm + 2 * M0 * d0) * w) * s) - (sMA : Int) * U_gap * v * (WL + 2 * 2 * dt3) * (w * (t * Y) - w * s) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hhaLlo (Int.natCast_nonneg sMA)
    rw [hU_eq]; grind
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    have h4D_6D : 4 * D * S_num ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (2 * D) (Nat.le_of_lt hlow); grind
    simp only [natCast_add_eq, natCast_mul_eq, Int.ofNat_sub h4D_6D]
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * ba_L ≤ (sMA : Int) * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * M0 * (v - 2 * α) * (dm - d0) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg M0)) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr h2α_le))) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdm_ge_d0))
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := h_baL_eq; grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t (t * Y) s w w (2 * dm) w
        ((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) (sMA * dm * w - (v * dm + 2 * M0 * d0) * w)
        2 sMA (2 * M0) WL Mt1 U_gap v dt3 s' α dt sMA ba_L
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hsMA_i hMt1_i hsMA_i hw_nn hWL_nn
        hD1_cast hS1_cast hD_i hS_i hZp_le_i hs'r_i hBdef rfl
        (Int.le_trans (by decide) hbaL_ge) hgt' (by grind) hhat_s hhalo_s hdt_i
      grind
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t (t * Y) s w w (2 * dm) w
        ((dm : Int) * dm - w * (r - 1)) ((dm : Int) * w - w * (r - 1))
        2 sMA (2 * M0) WL Mt1 U_gap v dt3 s' α dt 1 bq
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hsMA_i hMt1_i (by decide) hw_nn hWL_nn
        hD1_cast hS1_cast hD_i hS_i hZp_le_i hs'r_i hBdef rfl
        (Int.le_trans (by decide) hbq_ge) hgt' (by grind) hhqt' hhqlo' hdt_i
      grind
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    simp only [natCast_mul_eq]
    have h3D_2S : 3 * (D : Int) ≤ 2 * S_num := by
      have := Int.ofNat_le.mpr (Nat.le_of_not_lt hlow); simp only [natCast_mul_eq] at this; exact this
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * ba_L ≤ (sMA : Int) * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * M0 * (v - 2 * α) * (dm - d0) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg M0)) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr h2α_le))) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hdm_ge_d0))
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := h_baL_eq; grind)
      exact case3_highS_of_h D S_num B0_num j t (t * Y) s w w
        ((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) (sMA * dm * w - (v * dm + 2 * M0 * d0) * w)
        2 sMA WL Mt1 U_gap v dt3 s' α dt sMA ba_L
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hMt1_i hsMA_i hWL_nn hD1_cast
        hD_i hS_i (Int.le_trans (by decide) hbaL_ge) h3D_2S hs'r_i hBdef rfl
        hhat_s hhalo_s hdt_i
    · have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      exact case3_highS_of_h D S_num B0_num j t (t * Y) s w w
        ((dm : Int) * dm - w * (r - 1)) ((dm : Int) * w - w * (r - 1))
        2 sMA WL Mt1 U_gap v dt3 s' α dt 1 bq
        hjd_pos hjlo_i hjt_i hj_i hα_i hs'_i hU_i hv_i
        (by decide) hMt1_i (by decide) hWL_nn hD1_cast
        hD_i hS_i (Int.le_trans (by decide) hbq_ge) h3D_2S hs'r_i hBdef rfl
        hhqt' hhqlo' hdt_i

theorem case3_43_4_regimeA_core
    (k p dt e3 t s ℓ M w dm d0 r st j r' s' α β x1 v zp Mt Mt1 M0 Y sMA tmS17 WL dt3 WLdt WR WRdt D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hr : r = ℓ - M) (hr_ge : d0 + 3 ≤ r) (_hst : st < r)
    (hts' : t * s' ≤ s * j) (hj2 : 2 ≤ j) (hjt : j ≤ t)
    (hr'_eq : r' + st = r) (hs'_eq : s' + st = s)
    (hd0_lt_r' : d0 < r') (hd02 : d0 + 2 ≤ r') (hα_eq : α = r' - 1 - d0)
    (hx1_eq : x1 = r - d0 - 3) (hv_eq : v = x1 + 2)
    (hzp : 4 * p = 43 * k + zp) (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1)
    (hM0 : M0 = Mt1 + d0) (hY : Y = M0 + 1) (hsMA : sMA = s + M0)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hWL : WL = 4 * d0 + 3 * x1 + 6 * e3 + 2 * zp + 26)
    (hdt3 : dt3 = 2 * dt + 3) (hWLdt : WLdt = WL + 4 * dt3)
    (hWR : WR = x1 + 4 * e3 + zp + 2) (hWRdt : WRdt = WR + 2 * dt3)
    (hw_jdm : w ≤ j * dm)
    (hD_eq : D = w * j * (j - 1))
    (hS_eq : S_num = s' * (2 * j * dm - w))
    (hlhs0_eq : lhs0_num = s' * (j * j * dm * dm - w * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hβ_eq : β = M0 * d0) (hQa_eq : Qa = α * dm + β)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hU : U_gap = ℓ - 1 - dm) :
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  obtain ⟨h17k, htmS17_lin', ht17_lin, hs17_lin, hM17_lin, hdm17_lin, hw17_lin,
      hMt1_17_lin, hM0_17_lin, hY17_lin, hsMA17_lin⟩ :=
    case3_43_4_regimeA_lin1 k p dt e3 t s ℓ M w dm d0 r x1 zp Mt Mt1 M0 Y sMA tmS17
      hp ht hs hℓ hw hdm h3M hd0_eq hr hr_ge hx1_eq hzp hMt hMt1 hM0 hY hsMA htmS17 ht2
  obtain ⟨hvA_lin, hr1_lin, hWL_lin, _hdt3_lin, hWLdt_lin, hWR_lin, hWRdt_lin, hU_eq,
      hα_pos, hα_le_v, hs'_M0α, hs_M0v, hdm_ge_d0, hdm_M, hw_dm,
      hdt_lt, hr_pos, hs'pos, hwpos, hMpos, hM0pos, hs_pos, hMt1_pos⟩ :=
    case3_43_4_regimeA_lin2 k p dt e3 t s ℓ M w dm d0 r st r' s' α x1 v zp Mt Mt1 M0 WL dt3 WLdt WR WRdt U_gap
      hp ht ht2 hs hℓ h2M hw hdm h3M hd0_eq hr hr_ge hr'_eq hs'_eq hd0_lt_r' hd02 hα_eq hx1_eq hv_eq
      hzp hMt hMt1 hM0 hWL hdt3 hWLdt hWR hWRdt hU
  have htmS17_lin : 16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 55 = tmS17 := htmS17_lin'.symm
  have hd0u_lin : 1 * d0 + 0 * x1 + 0 * dt + 0 * e3 + 0 * zp + 0 = d0 := by simp
  have hdtu_lin : 0 * d0 + 0 * x1 + 1 * dt + 0 * e3 + 0 * zp + 0 = dt := by simp
  have hsMA_pos : 0 < sMA := by rw [hsMA]; exact Nat.add_pos_left hs_pos M0
  have hD_pos : 0 < D := by
    rw [hD_eq]; exact Nat.mul_pos (Nat.mul_pos hwpos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hj2)) (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hj2))
  let D1_t : Int := w * t - w
  let S1_t : Int := 2 * dm * t - w
  let bq_t : Int := ((dm : Int) * dm - w * (r - 1)) * t - (dm * w - w * (r - 1))
  have hD1t_pos : (1 : Int) ≤ D1_t := by
    have hc := cert_A_D1t d0 x1 dt e3 zp tmS17 (17 * w) htmS17_lin hw17_lin
    have h1 : (0 : Int) < 289 * D1_t := by
      rw [← htmS17] at hc; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc
      dsimp only [D1_t]; grind
    exact int_lt_unscale 289 (by decide) 0 D1_t h1
  have hS1t_pos : (1 : Int) ≤ S1_t := by
    have hc := cert_A_S1t d0 x1 dt e3 zp (17 * dm) (17 * t) (17 * w) hdm17_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 289 * S1_t := by
      dsimp only [S1_t]; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 289 (by decide) 0 S1_t h1
  have hbqt_pos : (1 : Int) ≤ bq_t := by
    have hc := cert_A_bqt d0 x1 dt e3 zp (17 * dm) (r - 1) (17 * t) (17 * w) hdm17_lin hr1_lin ht17_lin hw17_lin
    have h1 : (0 : Int) < 4913 * bq_t := by
      dsimp only [bq_t]; rw [Int.ofNat_sub hr_pos] at hc; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 bq_t h1
  have htailt : D1_t * v ≤ (s : Int) * S1_t := by
    have hc := cert_A_tailt d0 x1 dt e3 zp (17 * dm) (17 * s) (17 * t) tmS17 v (17 * w) hdm17_lin hs17_lin ht17_lin htmS17_lin hvA_lin hw17_lin
    have h1 : (4913 : Int) * (D1_t * v) ≤ 4913 * ((s : Int) * S1_t) := by
      rw [← htmS17] at hc; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc
      dsimp only [D1_t, S1_t]; grind
    exact int_unscale 4913 (by decide) _ _ h1
  let D1 : Int := w * j - w
  let S1 : Int := 2 * dm * j - w
  let bq : Int := ((dm : Int) * dm - w * (r - 1)) * j - (dm * w - w * (r - 1))
  have hwjdm_le : w * j * dm ≤ j * j * dm * dm := by
    have h1 := Nat.mul_le_mul_right (j * dm) hw_jdm; grind
  have hw2 : w ≤ 2 * j * dm := Nat.le_trans hw_jdm (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left (j * dm) (by decide))
  have hD1_cast : (D : Int) = (j : Int) * D1 := int_D_w_cast D w j (Nat.le_trans (by decide : 1 ≤ 2) hj2) hD_eq
  have hS1_cast : (S_num : Int) = (s' : Int) * S1 := by
    rw [hS_eq, natCast_mul_eq, Int.ofNat_sub hw2]
    simp only [natCast_mul_eq]; dsimp only [S1]; grind
  have hlhs0_cast : (lhs0_num : Int) = (s' : Int) * ((j : Int) * j * dm * dm - w * j * dm) := by
    rw [hlhs0_eq, natCast_mul_eq, Int.ofNat_sub hwjdm_le]
    simp only [natCast_mul_eq]
  have hB0_Q0_ge : (s' : Int) * j * bq ≤ (lhs0_num : Int) - (Q0 : Int) * D := by
    rw [hlhs0_cast, hD1_cast]
    have hQ0_c : (Q0 : Int) = (s' : Int) * ((r' : Int) - 1) := by
      rw [hQ0_eq, natCast_mul_eq, Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (by omega) hd02))]; grind
    rw [hQ0_c]
    have hr_ge_r' : (r' : Int) - 1 ≤ (r : Int) - 1 := by
      have : r' ≤ r := by rw [← hr'_eq]; exact Nat.le_add_right r' st
      have := Int.ofNat_le.mpr this; grind
    have hj_ge1 : (1 : Int) ≤ j := Int.ofNat_le.mpr (Nat.le_trans (by decide : 1 ≤ 2) hj2)
    have hd1_nn : (0 : Int) ≤ D1 := by
      dsimp only [D1]; have := Int.mul_le_mul_of_nonneg_left hj_ge1 (Int.natCast_nonneg w); grind
    have hnonneg : (0 : Int) ≤ (s' : Int) * j * D1 * (((r : Int) - 1) - ((r' : Int) - 1)) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg s') (Int.natCast_nonneg j)) hd1_nn) (Int.sub_nonneg.mpr hr_ge_r')
    dsimp only [D1, bq] at hnonneg ⊢; grind
  let ga_R : Int := ((M0 : Int) * w - s * dm) * j - M0 * w
  let ba_L : Int := ((sMA : Int) * dm * dm - (v * dm + 2 * M0 * d0) * w) * j - ((sMA : Int) * dm * w - (v * dm + 2 * M0 * d0) * w)
  have h_baR_eq : (s : Int) * ((lhs0_num : Int) - Qa * D) =
      (s' : Int) * j * (M * ga_R) + (D : Int) * M0 * (v - α) * (dm - d0) := by
    rw [hlhs0_cast, hD1_cast]
    have hQa_c : (Qa : Int) = (α : Int) * dm + M0 * d0 := by
      rw [hQa_eq, hβ_eq]; simp only [natCast_add_eq, natCast_mul_eq]
    rw [hQa_c]
    have hs_diff : (s : Int) = M0 + v := by rw [hs_M0v]; simp only [natCast_add_eq]
    have hs'_diff : (s' : Int) = M0 + α := by rw [hs'_M0α]; simp only [natCast_add_eq]
    have hdm_diff : (dm : Int) = M + d0 := by rw [hdm_M]; simp only [natCast_add_eq]
    have hw_diff : (w : Int) = dm + M := by rw [hw_dm]; simp only [natCast_add_eq]
    dsimp only [D1, ga_R]; grind
  have h_baL_eq : (sMA : Int) * ((lhs0_num : Int) - Qa * D) =
      (s' : Int) * j * ba_L + (D : Int) * M0 * (v - 2 * α) * (dm - d0) := by
    rw [hlhs0_cast, hD1_cast]
    have hQa_c : (Qa : Int) = (α : Int) * dm + M0 * d0 := by
      rw [hQa_eq, hβ_eq]; simp only [natCast_add_eq, natCast_mul_eq]
    rw [hQa_c]
    have hs_diff : (s : Int) = M0 + v := by rw [hs_M0v]; simp only [natCast_add_eq]
    have hs'_diff : (s' : Int) = M0 + α := by rw [hs'_M0α]; simp only [natCast_add_eq]
    have hsMA_diff : (sMA : Int) = s + M0 := by rw [hsMA]; simp only [natCast_add_eq]
    have hdm_diff : (dm : Int) = M + d0 := by rw [hdm_M]; simp only [natCast_add_eq]
    have hw_diff : (w : Int) = dm + M := by rw [hw_dm]; simp only [natCast_add_eq]
    dsimp only [D1, ba_L]; grind
  by_cases hBrR : v ≤ 2 * α
  · exact case3_43_4_regimeA_BrR k d0 x1 dt e3 zp t s M w dm r j r' s' α v Mt1 M0 sMA tmS17 WR dt3 WRdt D S_num lhs0_num Q0 Qa B0_num U_gap
      h17k ht17_lin hs17_lin hM17_lin hdm17_lin hw17_lin hMt1_17_lin hM0_17_lin hsMA17_lin hvA_lin hr1_lin hWR_lin hWRdt_lin htmS17_lin hdtu_lin
      htmS17 hWRdt hU_eq hts' hj2 hjt ht2 hα_pos hα_le_v hs'_M0α hs_M0v hsMA hdm_ge_d0 hdt_lt
      hr_pos hs'pos hwpos hMpos hM0pos hs_pos hMt1_pos hD_pos hw_jdm hB0_eq
      hD1t_pos hS1t_pos hbqt_pos htailt hD1_cast hS1_cast hB0_Q0_ge h_baR_eq hBrR
  · exact case3_43_4_regimeA_BrL d0 x1 dt e3 zp t s M w dm r j r' s' α v Mt1 M0 Y sMA tmS17 WL dt3 WLdt D S_num lhs0_num Q0 Qa B0_num U_gap
      ht17_lin hs17_lin hdm17_lin hw17_lin hMt1_17_lin hM0_17_lin hY17_lin hsMA17_lin hvA_lin hr1_lin hWL_lin hWLdt_lin htmS17_lin hd0u_lin hdtu_lin
      htmS17 hWLdt hU_eq hts' hj2 hjt ht2 hα_pos hα_le_v hs'_M0α hs_M0v hY hsMA hdm_ge_d0 hdt_lt
      hr_pos hs'pos hwpos hMpos hM0pos hs_pos hMt1_pos hsMA_pos hD_pos hw_jdm hB0_eq
      hD1t_pos hS1t_pos hbqt_pos htailt hD1_cast hS1_cast hB0_Q0_ge h_baL_eq hBrR

theorem case3_43_4_regimeA_w_lt_Mj_lin_v1
    (k p dt e3 t s M w d0 zp Mt Mt1 M0 : Nat)
    (h17k : 17 * k = 8 * d0 + 24 * dt + 12 * e3 + zp + 24)
    (ht : t + dt = 2 * k) (hs : s + dt + e3 = 3 * k)
    (hw : w = p - M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hℓ : t + s = M + d0 + 2)
    (hzp : 4 * p = 43 * k + zp) (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1) (hM0 : M0 = Mt1 + d0) (_htM : t < M) :
    23 * d0 + 86 * dt + 43 * e3 + 5 * zp + 0 * 0 + 86 = 17 * M ∧
    24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 55 = 17 * M0 ∧
    24 * d0 + 55 * dt + 19 * e3 + 3 * zp + 0 * 0 + 72 = 17 * s ∧
    16 * d0 + 31 * dt + 24 * e3 + 2 * zp + 0 * 0 + 48 = 17 * t ∧
    63 * d0 + 172 * dt + 86 * e3 + 10 * zp + 0 * 0 + 172 = 17 * w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem case3_43_4_regimeA_w_lt_Mj_lin_A
    (k p dt e3 t s M w d0 r x1 zp Mt Mt1 M0 : Nat)
    (h17k : 17 * k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36)
    (ht : t + dt = 2 * k) (hs : s + dt + e3 = 3 * k)
    (hw : w = p - M) (_h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hr : r = t + s - M) (hx1_eq : x1 = r - d0 - 3) (hr_ge : d0 + 3 ≤ r)
    (hzp : 4 * p = 43 * k + zp) (hMt : t + Mt = M) (hMt1 : Mt1 = Mt + 1) (hM0 : M0 = Mt1 + d0) (_htM : t < M) :
    23 * d0 + 43 * x1 + 86 * dt + 43 * e3 + 5 * zp + 129 = 17 * M ∧
    24 * d0 + 19 * x1 + 55 * dt + 19 * e3 + 3 * zp + 74 = 17 * M0 ∧
    24 * d0 + 36 * x1 + 55 * dt + 19 * e3 + 3 * zp + 108 = 17 * s ∧
    16 * d0 + 24 * x1 + 31 * dt + 24 * e3 + 2 * zp + 72 = 17 * t ∧
    63 * d0 + 86 * x1 + 172 * dt + 86 * e3 + 10 * zp + 258 = 17 * w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem case3_43_4_regimeA_w_lt_Mj
    (k p dt e3 t s ℓ M w dm d0 r st j r' s' zp Mt Mt1 M0 : Nat)
    (_hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (_ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (_h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (_hdm : dm = p - 2 * M) (h3M : 3 * M ≤ p) (hd0_eq : d0 = p - 3 * M)
    (hr : r = ℓ - M) (_hst : st < r) (hts' : t * s' ≤ s * j)
    (hr'_eq : r' + st = r) (hs'_eq : s' + st = s) (hd0_lt_r' : d0 < r') (hr'2 : 2 ≤ r')
    (hzp : 4 * p = 43 * k + zp) (hMt : Mt = M - t) (hMt1 : Mt1 = Mt + 1) (hM0 : M0 = Mt1 + d0)
    (htM : t < M) (hspos : 0 < s) :
    w < M * j := by
  by_cases hv0 : r ≤ d0 + 1
  · have hr_d0 : r = d0 + 1 := by omega
    have hd0_pos : 1 ≤ d0 := by omega
    let d0p := d0 - 1
    have h17k : 17 * k = 8 * d0p + 24 * dt + 12 * e3 + zp + 20 := by dsimp only [d0p]; omega
    have hc := cert_Av0_Mj_gt_w d0p dt e3 zp 0 (17 * M) (17 * s) (17 * t) (17 * w) (by omega) (by omega) (by omega) (by omega)
    have h_unsc : s * w < M * t * s := mul_17_cube_lt s w M t s hc
    have hM0_s : M0 = s := by omega
    have hs'M0 : s ≤ s' := by omega
    exact nat_mul_lt_of_le s w M t s s' j hspos h_unsc hs'M0 hts'
  · by_cases hr2 : r = d0 + 2
    · have h17k : 17 * k = 8 * d0 + 24 * dt + 12 * e3 + zp + 24 := by omega
      have hM_le_ℓ : M ≤ ℓ := Nat.le_of_lt (Nat.lt_of_sub_pos (by rw [← hr, hr2]; exact Nat.succ_pos _))
      have hℓ2 : t + s = M + d0 + 2 := by
        rw [← hℓ]; have hsub := Nat.sub_add_cancel hM_le_ℓ; rw [← hr, hr2] at hsub
        rw [← hsub, Nat.add_comm (d0 + 2) M, Nat.add_assoc]
      have htMt : t + Mt = M := by rw [hMt, Nat.add_sub_of_le (Nat.le_of_lt htM)]
      obtain ⟨hM17, hM0_17, hs17, ht17, hw17⟩ :=
        case3_43_4_regimeA_w_lt_Mj_lin_v1 k p dt e3 t s M w d0 zp Mt Mt1 M0
          h17k ht hs hw h3M hd0_eq hℓ2 hzp htMt hMt1 hM0 htM
      have hc := cert_Av1_Mj_gt_w d0 dt e3 zp 0 (17 * M) (17 * M0) (17 * s) (17 * t) (17 * w)
        hM17 hM0_17 hs17 ht17 hw17
      have h_unsc : s * w < M * t * M0 := mul_17_cube_lt s w M t M0 hc
      have hs'M0 : M0 ≤ s' := by omega
      exact nat_mul_lt_of_le s w M t M0 s' j hspos h_unsc hs'M0 hts'
    · let x1 := r - d0 - 3
      have h17k : 17 * k = 8 * d0 + 12 * x1 + 24 * dt + 12 * e3 + zp + 36 := by dsimp only [x1]; omega
      have hr_ts : r = t + s - M := by rw [← hℓ]; exact hr
      have hr_ge : d0 + 3 ≤ r := by omega
      have htMt : t + Mt = M := by rw [hMt, Nat.add_sub_of_le (Nat.le_of_lt htM)]
      obtain ⟨hM17, hM0_17, hs17, ht17, hw17⟩ :=
        case3_43_4_regimeA_w_lt_Mj_lin_A k p dt e3 t s M w d0 r x1 zp Mt Mt1 M0
          h17k ht hs hw h3M hd0_eq hr_ts rfl hr_ge hzp htMt hMt1 hM0 htM
      have hc := cert_A_Mj_gt_w d0 x1 dt e3 zp (17 * M) (17 * M0) (17 * s) (17 * t) (17 * w)
        hM17 hM0_17 hs17 ht17 hw17
      have h_unsc : s * w < M * t * M0 := mul_17_cube_lt s w M t M0 hc
      have hs'M0 : M0 ≤ s' := by omega
      exact nat_mul_lt_of_le s w M t M0 s' j hspos h_unsc hs'M0 hts'

theorem case3_43_4_regimeA
    (k p dt e3 t s ℓ M w dm d0 r st j : Nat)
    (_hk : 1 ≤ k) (hp : 43 * k ≤ 4 * p)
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
    let D := w * j * (j - 1)
    let S_num := s' * (2 * j * dm - w)
    let lhs0_num := s' * (j * j * dm * dm - w * j * dm)
    let Q0 := s' * (r' - 1)
    let α := r' - 1 - d0
    let β := (M - t + 1 + d0) * d0
    let Qa := α * dm + β
    let B0_num := lhs0_num - max Q0 Qa * D
    let U_gap := ℓ - 1 - dm
    (2 ≤ r' → 0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm) ∧
    (d0 + 2 ≤ r' → 0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧ w ≤ j * dm ∧
      (if 2 * S_num < 3 * D
       then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * (M - t + 1) * B0_num
       else U_gap * D * D * dt * α < 2 * S_num * (M - t + 1) * B0_num)) := by
  intro r' s' D S_num lhs0_num Q0 α β Qa B0_num U_gap
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have htM : t < M := by omega
  have hrs : r < s := by omega
  have hdm_M : dm = M + d0 := by omega
  have hw_dm : w = dm + M := by omega
  have hdm_pos : 1 ≤ dm := by omega
  have hts' : t * s' ≤ s * j := by
    have h1 : s * t ≤ s * j + t * st := by
      have hsub : s * (t - j) + s * j = s * t := by rw [← Nat.mul_add, Nat.sub_add_cancel hjt]
      omega
    have h2 : t * s' + t * st = t * s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : st ≤ s)]
    have hts_c : t * s = s * t := Nat.mul_comm t s
    omega
  let zp := 4 * p - 43 * k
  have hzp : 4 * p = 43 * k + zp := by omega
  let Mt := M - t
  let Mt1 := M - t + 1
  let M0 := Mt1 + d0
  have hs'pos : 0 < s' := by dsimp only [s']; omega
  have hwpos : 0 < w := by omega
  have hMpos : 0 < M := by omega
  have hspos : 0 < s := by omega
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact Nat.mul_pos (Nat.mul_pos hwpos (by omega)) (by omega)
  by_cases hr'2 : 2 ≤ r'
  · have hr'_eq : r' + st = r := Nat.sub_add_cancel (Nat.le_of_lt hst)
    have hs'_eq : s' + st = s := Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hst) (Nat.le_of_lt hrs))
    have h_w_lt_Mj : w < M * j :=
      case3_43_4_regimeA_w_lt_Mj k p dt e3 t s ℓ M w dm d0 r st j r' s' zp Mt Mt1 M0
        hp ht ht2 hs hℓ h2M hw hdm h3M hd0_eq hr hst hts' hr'_eq hs'_eq hd0_lt_r' hr'2 hzp rfl rfl rfl htM hspos
    have hw_jdm : w ≤ j * dm := by
      have h1 : M * j ≤ dm * j := Nat.mul_le_mul_right j (by omega : M ≤ dm)
      have h2 : dm * j = j * dm := Nat.mul_comm dm j
      omega
    by_cases hd02 : d0 + 2 ≤ r'
    · by_cases hr2 : r = d0 + 2
      · have hst0 : st = 0 := by dsimp only [r'] at hd02; omega
        have hj_eq : j = t := by
          rw [hst0, Nat.mul_zero] at h_tst
          have : t - j = 0 := by
            by_cases h0 : t - j = 0
            · exact h0
            · exfalso
              have h1 : 1 ≤ t - j := by omega
              have h2 := Nat.mul_le_mul_left s h1
              omega
          omega
        subst hj_eq; subst hst0
        have hr'eq : r' = d0 + 2 := by dsimp only [r']; omega
        have hs'eq : s' = s := by dsimp only [s']; omega
        have hℓM : ℓ = M + d0 + 2 := by omega
        have hU1 : U_gap = 1 := by dsimp only [U_gap]; omega
        have hα1 : α = 1 := by dsimp only [α]; omega
        have hQa1 : Qa = dm + β := by dsimp only [Qa]; rw [hα1, Nat.one_mul]
        have hQ01 : Q0 = s * (d0 + 1) := by dsimp only [Q0]; rw [hs'eq, hr'eq]; simp
        have hv1 := case3_43_4_regimeA_v1 k p dt e3 j s ℓ M w dm d0 hp ht ht2 hs hℓ h2M hw hdm h3M hd0_eq hℓM htM hdm_pos
        dsimp only [D, S_num, lhs0_num, Q0, β, Qa, B0_num, U_gap, r', s', α] at *
        rw [hQa1, hQ01, hU1, hα1]
        simp only [Nat.mul_one, Nat.one_mul] at hv1 ⊢
        exact ⟨fun _ => ⟨hD_pos, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) hv1.2.2.1, hw_jdm⟩,
          fun _ => ⟨hv1.1, hv1.2.1, hv1.2.2.1, hw_jdm, hv1.2.2.2⟩⟩
      · have hr_ge : d0 + 3 ≤ r := by dsimp only [r'] at hd02; omega
        let x1 := r - d0 - 3
        let v := x1 + 2
        let Y := M0 + 1
        let sMA := s + M0
        let tmS17 := 17 * (t - 1)
        let WL := 4 * d0 + 3 * x1 + 6 * e3 + 2 * zp + 26
        let dt3 := 2 * dt + 3
        let WLdt := WL + 4 * dt3
        let WR := x1 + 4 * e3 + zp + 2
        let WRdt := WR + 2 * dt3
        have hMt : t + Mt = M := by dsimp only [Mt]; omega
        have hcore := case3_43_4_regimeA_core k p dt e3 t s ℓ M w dm d0 r st j r' s' α β x1 v zp Mt Mt1 M0 Y sMA tmS17 WL dt3 WLdt WR WRdt D S_num lhs0_num Q0 Qa B0_num U_gap
          hp ht ht2 hs hℓ h2M hw hdm h3M hd0_eq hr hr_ge hst hts' hj2 hjt hr'_eq hs'_eq hd0_lt_r' hd02 rfl rfl rfl hzp hMt rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw_jdm rfl rfl rfl rfl rfl rfl rfl rfl
        have hQ0_lt : Q0 * D < lhs0_num := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hcore.2.2.1
        exact ⟨fun _ => ⟨hD_pos, hQ0_lt, hw_jdm⟩, fun _ => ⟨hcore.1, hcore.2.1, hcore.2.2.1, hw_jdm, hcore.2.2.2⟩⟩
    · refine ⟨fun _ => ?_, fun h => absurd h hd02⟩
      have hr'eq : r' = d0 + 1 := by omega
      have hQ0_lt : Q0 * D < lhs0_num := by
        have hid : (lhs0_num : Int) - Q0 * D = s' * j * M * (M * j - w) := by
          have hrm1 : (r' : Int) - 1 = d0 := by rw [hr'eq]; simp
          have hdmm : (dm : Int) = M + d0 := by rw [hdm_M]; simp only [natCast_add_eq]
          have hwdm : (w : Int) = dm + M := by rw [hw_dm]; simp only [natCast_add_eq]
          have hjdm_le : w * j * dm ≤ j * j * dm * dm := by
            have := Nat.mul_le_mul_right (j * dm) hw_jdm; grind
          dsimp only [lhs0_num, Q0, D]
          rw [natCast_mul_eq, Int.ofNat_sub hjdm_le]
          simp only [natCast_mul_eq]
          rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) hr'2), Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) hj2)]
          have h1c : ((1 : Nat) : Int) = 1 := rfl
          rw [h1c, hrm1]
          grind
        have hMjw : (1 : Int) ≤ M * j - w := by
          have := Int.ofNat_le.mpr (by omega : w + 1 ≤ M * j); simp only [natCast_add_eq, natCast_mul_eq] at this; omega
        have hpos : (0 : Int) < s' * j * M * (M * j - w) :=
          Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) hj2))) (Int.ofNat_lt.mpr hMpos)) hMjw
        exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp (hid ▸ hpos))
      exact ⟨hD_pos, hQ0_lt, hw_jdm⟩
  · refine ⟨fun h => absurd h hr'2, fun h => absurd h (by omega)⟩


theorem case3_43_4_regimeB_r2_eps0_core
    (k p dt e3 t s ℓ M w dm u b2 zp Mt Mt1 UB dt3 W Wdt tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hu : p + 1 + u = 3 * M) (hℓM : ℓ = 2 + M) (htM : t < M)
    (_hdm_pos : 1 ≤ dm)
    (hzp : 4 * p = 43 * k + zp)
    (hb2_eq : b2 + 0 = M)
    (hMt_eq : t + Mt = M) (hMt1_eq : Mt1 = Mt + 1)
    (hUB_eq : UB = u + 2) (hdt3_eq : dt3 = 2 * dt + 3)
    (hW_eq : W = 5 * u + 2 * dt + 16 * e3 + zp + 12) (hWdt_eq : Wdt = W + 8 * dt3)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hD_eq : D = 4 * b2 * t * (t - 1))
    (hS_eq : S_num = s * (4 * (t * dm - b2)))
    (hlhs0_eq : lhs0_num = s * (t * t * (b2 * dm + dm * dm) - 4 * b2 * t * dm))
    (hQ0_eq : Q0 = s) (hQa_eq : Qa = dm)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hU_eq : U_gap = ℓ - 1 - dm) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ t * dm ∧
    0 < S_num ∧ D ≤ S_num * t ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) + 4 * D * S_num * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt < 2 * S_num * Mt1 * B0_num) := by
  have hs_pos : 0 < s := by omega
  have hMt1_pos : 1 ≤ Mt1 := by omega
  have hUB_pos : 0 < UB := by omega
  have hdt_lt : 2 * dt < dt3 := by omega
  obtain ⟨h17k, ht17_lin, hs17_lin, hdm17_lin, hw17_lin, hMt17_lin, hMt1_17_lin, htmS17_lin,
      hM17_lin, hUB_lin, hW_lin, hWdt_lin, hdtu_lin, hU_ub⟩ :=
    case3_43_4_regimeB_r2_lin k p dt e3 t s ℓ M w dm u zp Mt Mt1 UB dt3 W Wdt tmS17 U_gap
      hp ht ht2 hs hℓ h2M hw hdm hu hℓM htM hzp hMt_eq hMt1_eq hUB_eq hdt3_eq hW_eq hWdt_eq htmS17 hU_eq
  have hb2_17_lin : 20 * u + 86 * dt + 43 * e3 + 5 * zp + 106 = 17 * b2 :=
    lin_b2_of_M (20 * u + 86 * dt + 43 * e3 + 5 * zp) 106 M b2 0 hM17_lin hb2_eq (by decide)
  have hb2_pos : 1 ≤ b2 := nat_pos_of_int_lt_17 b2 (cert_B2_0_b2pos u dt e3 zp 0 (17 * b2) hb2_17_lin)
  have hdmm_pos : 1 ≤ dm := nat_pos_of_int_lt_17 dm (cert_B2_0_dmm u dt e3 zp 0 (17 * dm) hdm17_lin)
  have hD1_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2 := by
    have hc := cert_B2_0_D1t u dt e3 zp 0 (17 * b2) tmS17 hb2_17_lin htmS17_lin
    rw [← htmS17] at hc
    have h1 : (0 : Int) < 289 * (4 * (b2 : Int) * t - 4 * b2) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    exact int_lt_unscale 289 (by decide) 0 _ h1
  have hS1_pos : (1 : Int) ≤ 4 * dm * t - 4 * b2 := by
    have hc := cert_B2_0_S1t u dt e3 zp 0 (17 * b2) (17 * dm) (17 * t) hb2_17_lin hdm17_lin ht17_lin
    have h1 : (0 : Int) < 289 * (4 * (dm : Int) * t - 4 * b2) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 289 (by decide) 0 _ h1
  have hwj : w ≤ t * dm := by
    have hc := cert_B2_0_wj u dt e3 zp 0 (17 * dm) (17 * t) (17 * w) hdm17_lin ht17_lin hw17_lin
    have h1 : (289 : Int) * w ≤ 289 * ((t : Int) * dm) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    have := int_unscale 289 (by decide) w ((t : Int) * dm) h1
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact this)
  have hbqt : (1 : Int) ≤ ((b2 : Int) * dm + dm * dm - 4 * b2) * t - (4 * b2 * dm - 4 * b2) := by
    have hc := cert_B2_0_bqt u dt e3 zp 0 (17 * b2) (17 * dm) (17 * t) hb2_17_lin hdm17_lin ht17_lin
    have h1 : (0 : Int) < 4913 * (((b2 : Int) * dm + dm * dm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hbat : (1 : Int) ≤ ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm) := by
    have hc := cert_B2_0_bat u dt e3 zp 0 (17 * b2) (17 * dm) (17 * s) (17 * t) hb2_17_lin hdm17_lin hs17_lin ht17_lin
    have h1 : (0 : Int) < 83521 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have htail : (4 : Int) * b2 * t - 4 * b2 ≤ (s : Int) * (4 * dm * t - 4 * b2) := by
    have hc := cert_B2_0_tailt u dt e3 zp 0 (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 hb2_17_lin hdm17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * (4 * b2 * t - 4 * b2) ≤ 4913 * ((s : Int) * (4 * dm * t - 4 * b2)) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    exact int_unscale 4913 (by decide) _ _ h1
  have hgt : 0 ≤ (s : Int) * (4 * dm * t - 4 * b2) * W - 4 * 1 * (6 * t * (4 * (b2 : Int) * t - 4 * b2) - 2 * (2 * s) * (4 * dm * t - 4 * b2)) := by
    have hc := cert_B2_0_gt u dt e3 zp 0 W (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 hW_lin hb2_17_lin hdm17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * (4 * dm * t - 4 * b2) * W -
        4 * (6 * t * (4 * (b2 : Int) * t - 4 * b2) - 2 * (2 * s) * (4 * dm * t - 4 * b2))) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    have h2 := int_unscale 4913 (by decide) 0 _ h1
    grind
  have hhqt : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) -
      1 * (UB : Int) * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2) := by
    have hc := cert_B2_0_hqt u dt e3 zp 0 (17 * Mt1) UB Wdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 hMt1_17_lin hUB_lin hWdt_lin hb2_17_lin hdm17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17, hWdt_eq] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) -
        UB * (W + 8 * dt3) * (4 * b2 * t - 4 * b2)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    have h2 := int_unscale 1419857 (by decide) 0 _ h1
    grind
  have hhat : 0 ≤ 48 * (Mt1 : Int) * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) -
      UB * (W + 8 * dt3) * (4 * b2 * t - 4 * b2) := by
    have hc := cert_B2_0_hat u dt e3 zp 0 (17 * Mt1) UB Wdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 hMt1_17_lin hUB_lin hWdt_lin hb2_17_lin hdm17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17, hWdt_eq] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) -
        UB * (W + 8 * dt3) * (4 * b2 * t - 4 * b2)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hD_pos : 0 < D := by rw [hD_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb2_pos) (by omega)) (by omega)
  let D1 : Int := 4 * b2 * t - 4 * b2
  let S1 : Int := 4 * dm * t - 4 * b2
  let bq : Int := ((b2 : Int) * dm + dm * dm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)
  let ba : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)
  have hb2t_dmm : b2 ≤ t * dm := by
    have h1 : 4 * (b2 : Int) ≤ 4 * ((t : Int) * dm) := by grind
    have h2 := int_unscale 4 (by decide) b2 ((t : Int) * dm) h1
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h2)
  have h4bt_le : 4 * b2 * t * dm ≤ t * t * (b2 * dm + dm * dm) := by
    have h1 : (4 * b2 * t * dm : Int) ≤ t * t * (b2 * dm + dm * dm) := by
      have hid2 : (t : Int) * t * (b2 * dm + dm * dm) - 4 * b2 * t * dm =
          t * bq + t * D1 := by dsimp only [bq, D1]; grind
      have ht1 : (0 : Int) ≤ t * bq := Int.mul_nonneg (by omega) (Int.le_trans (by decide : (0 : Int) ≤ 1) hbqt)
      have ht2p : (0 : Int) ≤ t * D1 := Int.mul_nonneg (by omega) (Int.le_trans (by decide : (0 : Int) ≤ 1) hD1_pos)
      omega
    exact Int.ofNat_le.mp (by simp only [natCast_add_eq, natCast_mul_eq] at h1 ⊢; exact h1)
  have hD_cast : (D : Int) = (t : Int) * D1 := int_D_b2_cast D b2 t (by omega) hD_eq
  have hS_cast : (S_num : Int) = (s : Int) * S1 := by
    rw [hS_eq, natCast_mul_eq, natCast_mul_eq, Int.ofNat_sub hb2t_dmm, natCast_mul_eq]
    dsimp only [S1]; grind
  have hlhs0_cast : (lhs0_num : Int) = (s : Int) * (t * t * (b2 * dm + dm * dm) - 4 * b2 * t * dm) := by
    rw [hlhs0_eq, natCast_mul_eq, Int.ofNat_sub h4bt_le]
    simp only [natCast_add_eq, natCast_mul_eq]; grind
  have hB0_Q0_eq : (lhs0_num : Int) - Q0 * D = s * t * bq := by
    rw [hlhs0_cast, hD_cast, hQ0_eq]; dsimp only [D1, bq]; grind
  have hB0_Qa_eq : (lhs0_num : Int) - Qa * D = t * ba := by
    rw [hlhs0_cast, hD_cast, hQa_eq]; dsimp only [D1, ba]; grind
  have hS_pos : 0 < S_num := by
    have : (0 : Int) < S_num := by rw [hS_cast]; exact Int.mul_pos (Int.ofNat_lt.mpr hs_pos) (Int.lt_of_lt_of_le (by decide) hS1_pos)
    exact Int.ofNat_lt.mp this
  have hDa_St : D ≤ S_num * t := by
    have h1 := int_D_le_St D S_num t D1 S1 s (Int.natCast_nonneg t) hD_cast hS_cast htail
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h1)
  have hQ0_lt : Q0 * D < lhs0_num := by
    have : (0 : Int) < (s : Int) * t * bq := Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs_pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2))) (Int.lt_of_lt_of_le (by decide) hbqt)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp (hB0_Q0_eq ▸ this))
  have hQa_lt : Qa * D < lhs0_num := by
    have : (0 : Int) < (t : Int) * ba := Int.mul_pos (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2)) (Int.lt_of_lt_of_le (by decide) hbat)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp (hB0_Qa_eq ▸ this))
  have hmax_lt : max Q0 Qa * D < lhs0_num := by
    by_cases hm : Q0 ≤ Qa
    · rw [Nat.max_eq_right hm]; exact hQa_lt
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)]; exact hQ0_lt
  refine ⟨hD_pos, hQ0_lt, hwj, hS_pos, hDa_St, hmax_lt, ?_⟩
  have hhat_s : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) -
      (s : Int) * UB * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2) := by
    have h1 := int_scale_h_le s 48 Mt1 ba UB 1 (W + 8 * dt3) D1 (Int.natCast_nonneg s) (by simpa only [Int.mul_one] using hhat)
    dsimp only [ba, D1] at h1; grind
  have hhqt_s : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) -
      1 * (UB : Int) * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2) := hhqt
  have hgt_1 : 0 ≤ 1 * (s : Int) * (4 * dm * t - 4 * b2 * 1) * W -
      4 * 1 * (6 * t * (4 * (b2 : Int) * t - 4 * b2 * 1) - 2 * 1 * (2 * s) * (4 * dm * t - 4 * b2 * 1)) := by
    simpa only [Int.one_mul, Int.mul_one] using hgt
  have hhat_s1 : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm) * 1) -
      (s : Int) * UB * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2 * 1) := by
    simpa only [Int.one_mul, Int.mul_one] using hhat_s
  have hhqt_s1 : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2) * t - (4 * b2 * dm - 4 * b2) * 1) -
      1 * (UB : Int) * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2 * 1) := by
    simpa only [Int.one_mul, Int.mul_one] using hhqt_s
  have ht_pos_i : (0 : Int) < t := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2)
  have hs_pos_i : (0 : Int) < s := Int.ofNat_lt.mpr hs_pos
  have hUB_pos_i : (0 : Int) < UB := Int.ofNat_lt.mpr hUB_pos
  have hMt1_pos_i : (1 : Int) ≤ Mt1 := Int.ofNat_le.mpr hMt1_pos
  have hW_nn : (0 : Int) ≤ W := Int.natCast_nonneg W
  have h4b2_nn : (0 : Int) ≤ 6 * (4 : Int) * 1 * (4 * b2) := Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.natCast_nonneg b2))
  have hD_pos_i : (0 : Int) < D := Int.ofNat_lt.mpr hD_pos
  have hS_pos_i : (0 : Int) < S_num := Int.ofNat_lt.mpr hS_pos
  have hdt_lt_i : (2 : Int) * dt < dt3 := by
    have := Int.ofNat_lt.mpr hdt_lt; simp only [natCast_mul_eq] at this; exact this
  have h_le_ts : (t : Int) ≤ t * 1 := by rw [Int.mul_one]; exact Int.le_refl _
  have h_le_ss : (1 : Int) * s ≤ 1 * s := Int.le_refl _
  have h_le_2s : 2 * (s : Int) ≤ 2 * s := Int.le_refl _
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    have h4D_6D : 4 * D * S_num ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (2 * D) (Nat.le_of_lt hlow); grind
    simp only [natCast_add_eq, natCast_mul_eq, Int.ofNat_sub h4D_6D]
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = t * ba := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]; exact hB0_Qa_eq
      have hBdef : (s : Int) * t * ba ≤ s * B0_num := by rw [hB0_eq_i]; grind
      have hbridge := case3_lowS_bridge D S_num B0_num t t t 1 (4 * b2) (4 * b2) (4 * dm) (4 * b2)
        ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) (4 * s * b2 * dm - 4 * b2 * dm) 4 s (2 * s) W Mt1 UB 1 dt3 s 1 dt s ba
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hs_pos_i hMt1_pos_i hs_pos_i h4b2_nn hW_nn
        hD_cast hS_cast hD_pos_i hS_pos_i (Int.le_refl _) h_le_ss hBdef rfl
        (Int.le_trans (by decide) hbat) hgt hgt_1 hhat_s hhat_s1 hdt_lt_i
      rw [hU_ub]; grind
    · have hB0_eq_i : (B0_num : Int) = s * t * bq := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]; exact hB0_Q0_eq
      have hBdef : (s : Int) * t * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; grind
      have hbridge := case3_lowS_bridge D S_num B0_num t t t 1 (4 * b2) (4 * b2) (4 * dm) (4 * b2)
        ((b2 : Int) * dm + dm * dm - 4 * b2) (4 * b2 * dm - 4 * b2) 4 s (2 * s) W Mt1 UB 1 dt3 s 1 dt 1 bq
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hs_pos_i hMt1_pos_i (by decide) h4b2_nn hW_nn
        hD_cast hS_cast hD_pos_i hS_pos_i (Int.le_refl _) h_le_ss hBdef rfl
        (Int.le_trans (by decide) hbqt) hgt hgt_1 hhqt_s hhqt_s1 hdt_lt_i
      rw [hU_ub]; grind
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    simp only [natCast_mul_eq]
    have h3D_2S : 3 * (D : Int) ≤ 2 * S_num := by
      have := Int.ofNat_le.mpr (Nat.le_of_not_lt hlow); simp only [natCast_mul_eq] at this; exact this
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = t * ba := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]; exact hB0_Qa_eq
      have hBdef : (s : Int) * t * ba ≤ s * B0_num := by rw [hB0_eq_i]; grind
      have hbridge := case3_highS_of_h D S_num B0_num t t t 1 (4 * b2) (4 * b2)
        ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * dm) (4 * s * b2 * dm - 4 * b2 * dm) 4 s W Mt1 UB 1 dt3 s 1 dt s ba
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hMt1_pos_i hs_pos_i hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide) hbat) h3D_2S h_le_ss hBdef rfl
        hhat_s hhat_s1 hdt_lt_i
      rw [hU_ub]; grind
    · have hB0_eq_i : (B0_num : Int) = s * t * bq := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]; exact hB0_Q0_eq
      have hBdef : (s : Int) * t * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; grind
      have hbridge := case3_highS_of_h D S_num B0_num t t t 1 (4 * b2) (4 * b2)
        ((b2 : Int) * dm + dm * dm - 4 * b2) (4 * b2 * dm - 4 * b2) 4 s W Mt1 UB 1 dt3 s 1 dt 1 bq
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hMt1_pos_i (by decide) hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide) hbqt) h3D_2S h_le_ss hBdef rfl
        hhqt_s hhqt_s1 hdt_lt_i
      rw [hU_ub]; grind

theorem case3_43_4_regimeB_r2_eps0
    (k p dt e3 t s ℓ M w dm u : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hu : p + 1 + u = 3 * M) (hℓM : ℓ = 2 + M) (htM : t < M)
    (hdm_pos : 1 ≤ dm) (heps_eq : dm % 2 = 0) :
    let m0 := (dm + 1) / 2
    let eps := 2 * m0 - dm
    let b2 := M - eps
    let D := 4 * b2 * t * (t - 1)
    let S_num := 4 * s * (t * (dm - eps) - b2)
    let lhs0_num := s * (t * t * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * t * dm)
    let Q0 := s
    let Qa := dm
    let B0_num := lhs0_num - max Q0 Qa * D
    let U_gap := ℓ - 1 - dm
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ t * dm ∧
    0 < S_num ∧ D ≤ S_num * t ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) + 4 * D * S_num * dt) < 12 * S_num * (M - t + 1) * B0_num
     else U_gap * D * D * dt < 2 * S_num * (M - t + 1) * B0_num) := by
  intro m0 eps b2 D S_num lhs0_num Q0 Qa B0_num U_gap
  have heps_v : eps = 0 := by dsimp only [m0, eps]; omega
  let zp := 4 * p - 43 * k
  have hzp : 4 * p = 43 * k + zp := by omega
  let Mt := M - t
  let Mt1 := Mt + 1
  let UB := u + 2
  let dt3 := 2 * dt + 3
  let W := 5 * u + 2 * dt + 16 * e3 + zp + 12
  let Wdt := W + 8 * dt3
  let tmS17 := 17 * (t - 1)
  have hMt_eq : t + Mt = M := by dsimp only [Mt]; omega
  have hb2_eq : b2 + 0 = M := by dsimp only [b2]; rw [heps_v]; omega
  have hS_eq : S_num = s * (4 * (t * dm - b2)) := by dsimp only [S_num]; rw [heps_v, Nat.sub_zero, Nat.mul_assoc, Nat.mul_left_comm 4 s]
  have hlhs0_eq : lhs0_num = s * (t * t * (b2 * dm + dm * dm) - 4 * b2 * t * dm) := by
    dsimp only [lhs0_num]; rw [heps_v, Nat.add_zero, Nat.sub_zero]
  exact case3_43_4_regimeB_r2_eps0_core
    k p dt e3 t s ℓ M w dm u b2 zp Mt Mt1 UB dt3 W Wdt tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap
    hp ht ht2 hs hℓ h2M hw hdm hu hℓM htM hdm_pos hzp hb2_eq
    hMt_eq rfl rfl rfl rfl rfl rfl rfl hS_eq hlhs0_eq rfl rfl rfl rfl


theorem case3_43_4_regimeB_r2_eps1_core
    (k p dt e3 t s ℓ M w dm u b2 dp dmm zp Mt Mt1 UB dt3 W Wdt tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hu : p + 1 + u = 3 * M) (hℓM : ℓ = 2 + M) (htM : t < M)
    (_hdm_pos : 1 ≤ dm)
    (hzp : 4 * p = 43 * k + zp)
    (hb2_eq : b2 + 1 = M)
    (hdp_eq : dp = dm + 1) (hdmm_eq : dmm + 1 = dm) (_heps_sub : 1 ≤ dm)
    (hMt_eq : t + Mt = M) (hMt1_eq : Mt1 = Mt + 1)
    (hUB_eq : UB = u + 2) (hdt3_eq : dt3 = 2 * dt + 3)
    (hW_eq : W = 5 * u + 2 * dt + 16 * e3 + zp + 12) (hWdt_eq : Wdt = W + 8 * dt3)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hD_eq : D = 4 * b2 * t * (t - 1))
    (hS_eq : S_num = s * (4 * (t * dmm - b2)))
    (hlhs0_eq : lhs0_num = s * (t * t * (b2 * dp + dmm * dmm) - 4 * b2 * t * dm))
    (hQ0_eq : Q0 = s) (hQa_eq : Qa = dm)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hU_eq : U_gap = ℓ - 1 - dm) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ t * dm ∧
    0 < S_num ∧ D ≤ S_num * t ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) + 4 * D * S_num * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt < 2 * S_num * Mt1 * B0_num) := by
  have hs_pos : 0 < s := by omega
  have hMt1_pos : 1 ≤ Mt1 := by omega
  have hUB_pos : 0 < UB := by omega
  have hdt_lt : 2 * dt < dt3 := by omega
  obtain ⟨h17k, ht17_lin, hs17_lin, hdm17_lin, hw17_lin, hMt17_lin, hMt1_17_lin, htmS17_lin,
      hM17_lin, hUB_lin, hW_lin, hWdt_lin, hdtu_lin, hU_ub⟩ :=
    case3_43_4_regimeB_r2_lin k p dt e3 t s ℓ M w dm u zp Mt Mt1 UB dt3 W Wdt tmS17 U_gap
      hp ht ht2 hs hℓ h2M hw hdm hu hℓM htM hzp hMt_eq hMt1_eq hUB_eq hdt3_eq hW_eq hWdt_eq htmS17 hU_eq
  have hb2_17_lin : 20 * u + 86 * dt + 43 * e3 + 5 * zp + 89 = 17 * b2 :=
    lin_b2_of_M (20 * u + 86 * dt + 43 * e3 + 5 * zp) 106 M b2 1 hM17_lin hb2_eq (by decide)
  have hdp_17_lin : 3 * u + 86 * dt + 43 * e3 + 5 * zp + 106 = 17 * dp :=
    lin_dp_of_dm (3 * u + 86 * dt + 43 * e3 + 5 * zp) 89 dm dp 1 hdm17_lin hdp_eq
  have hdmm_17_lin : 3 * u + 86 * dt + 43 * e3 + 5 * zp + 72 = 17 * dmm :=
    lin_dmm_of_dm (3 * u + 86 * dt + 43 * e3 + 5 * zp) 89 dm dmm 1 hdm17_lin hdmm_eq (by decide)
  have hb2_pos : 1 ≤ b2 := nat_pos_of_int_lt_17 b2 (cert_B2_1_b2pos u dt e3 zp 0 (17 * b2) hb2_17_lin)
  have hdmm_pos : 1 ≤ dmm := nat_pos_of_int_lt_17 dmm (cert_B2_1_dmm u dt e3 zp 0 (17 * dmm) hdmm_17_lin)
  have hD1_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2 := by
    have hc := cert_B2_1_D1t u dt e3 zp 0 (17 * b2) tmS17 hb2_17_lin htmS17_lin
    rw [← htmS17] at hc
    have h1 : (0 : Int) < 289 * (4 * (b2 : Int) * t - 4 * b2) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    exact int_lt_unscale 289 (by decide) 0 _ h1
  have hS1_pos : (1 : Int) ≤ 4 * dmm * t - 4 * b2 := by
    have hc := cert_B2_1_S1t u dt e3 zp 0 (17 * b2) (17 * dmm) (17 * t) hb2_17_lin hdmm_17_lin ht17_lin
    have h1 : (0 : Int) < 289 * (4 * (dmm : Int) * t - 4 * b2) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 289 (by decide) 0 _ h1
  have hwj : w ≤ t * dm := by
    have hc := cert_B2_1_wj u dt e3 zp 0 (17 * dm) (17 * t) (17 * w) hdm17_lin ht17_lin hw17_lin
    have h1 : (289 : Int) * w ≤ 289 * ((t : Int) * dm) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    have := int_unscale 289 (by decide) w ((t : Int) * dm) h1
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact this)
  have hbqt : (1 : Int) ≤ ((b2 : Int) * dp + dmm * dmm - 4 * b2) * t - (4 * b2 * dm - 4 * b2) := by
    have hc := cert_B2_1_bqt u dt e3 zp 0 (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * t) hb2_17_lin hdm17_lin hdmm_17_lin hdp_17_lin ht17_lin
    have h1 : (0 : Int) < 4913 * (((b2 : Int) * dp + dmm * dmm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hbat : (1 : Int) ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm) := by
    have hc := cert_B2_1_bat u dt e3 zp 0 (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) hb2_17_lin hdm17_lin hdmm_17_lin hdp_17_lin hs17_lin ht17_lin
    have h1 : (0 : Int) < 83521 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have htail : (4 : Int) * b2 * t - 4 * b2 ≤ (s : Int) * (4 * dmm * t - 4 * b2) := by
    have hc := cert_B2_1_tailt u dt e3 zp 0 (17 * b2) (17 * dmm) (17 * s) (17 * t) tmS17 hb2_17_lin hdmm_17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * (4 * b2 * t - 4 * b2) ≤ 4913 * ((s : Int) * (4 * dmm * t - 4 * b2)) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    exact int_unscale 4913 (by decide) _ _ h1
  have hgt : 0 ≤ (s : Int) * (4 * dmm * t - 4 * b2) * W - 4 * 1 * (6 * t * (4 * (b2 : Int) * t - 4 * b2) - 2 * (2 * s) * (4 * dmm * t - 4 * b2)) := by
    have hc := cert_B2_1_gt u dt e3 zp 0 W (17 * b2) (17 * dmm) (17 * s) (17 * t) tmS17 hW_lin hb2_17_lin hdmm_17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * (4 * dmm * t - 4 * b2) * W -
        4 * (6 * t * (4 * (b2 : Int) * t - 4 * b2) - 2 * (2 * s) * (4 * dmm * t - 4 * b2))) := by
      simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    have h2 := int_unscale 4913 (by decide) 0 _ h1
    grind
  have hhqt : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) -
      1 * (UB : Int) * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2) := by
    have hc := cert_B2_1_hqt u dt e3 zp 0 (17 * Mt1) UB Wdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 hMt1_17_lin hUB_lin hWdt_lin hb2_17_lin hdm17_lin hdmm_17_lin hdp_17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17, hWdt_eq] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) -
        UB * (W + 8 * dt3) * (4 * b2 * t - 4 * b2)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    have h2 := int_unscale 1419857 (by decide) 0 _ h1
    grind
  have hhat : 0 ≤ 48 * (Mt1 : Int) * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) -
      UB * (W + 8 * dt3) * (4 * b2 * t - 4 * b2) := by
    have hc := cert_B2_1_hat u dt e3 zp 0 (17 * Mt1) UB Wdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 hMt1_17_lin hUB_lin hWdt_lin hb2_17_lin hdm17_lin hdmm_17_lin hdp_17_lin hs17_lin ht17_lin htmS17_lin
    rw [← htmS17, hWdt_eq] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) -
        UB * (W + 8 * dt3) * (4 * b2 * t - 4 * b2)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (by omega : 1 ≤ t)] at hc; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hD_pos : 0 < D := by rw [hD_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb2_pos) (by omega)) (by omega)
  let D1 : Int := 4 * b2 * t - 4 * b2
  let S1 : Int := 4 * dmm * t - 4 * b2
  let bq : Int := ((b2 : Int) * dp + dmm * dmm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)
  let ba : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)
  have hb2t_dmm : b2 ≤ t * dmm := by
    have h1 : 4 * (b2 : Int) ≤ 4 * ((t : Int) * dmm) := by grind
    have h2 := int_unscale 4 (by decide) b2 ((t : Int) * dmm) h1
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h2)
  have h4bt_le : 4 * b2 * t * dm ≤ t * t * (b2 * dp + dmm * dmm) := by
    have h1 : (4 * b2 * t * dm : Int) ≤ t * t * (b2 * dp + dmm * dmm) := by
      have hid2 : (t : Int) * t * (b2 * dp + dmm * dmm) - 4 * b2 * t * dm =
          t * bq + t * D1 := by dsimp only [bq, D1]; grind
      have ht1 : (0 : Int) ≤ t * bq := Int.mul_nonneg (by omega) (Int.le_trans (by decide : (0 : Int) ≤ 1) hbqt)
      have ht2p : (0 : Int) ≤ t * D1 := Int.mul_nonneg (by omega) (Int.le_trans (by decide : (0 : Int) ≤ 1) hD1_pos)
      omega
    exact Int.ofNat_le.mp (by simp only [natCast_add_eq, natCast_mul_eq] at h1 ⊢; exact h1)
  have hD_cast : (D : Int) = (t : Int) * D1 := int_D_b2_cast D b2 t (by omega) hD_eq
  have hS_cast : (S_num : Int) = (s : Int) * S1 := by
    rw [hS_eq, natCast_mul_eq, natCast_mul_eq, Int.ofNat_sub hb2t_dmm, natCast_mul_eq]
    dsimp only [S1]; grind
  have hlhs0_cast : (lhs0_num : Int) = (s : Int) * (t * t * (b2 * dp + dmm * dmm) - 4 * b2 * t * dm) := by
    rw [hlhs0_eq, natCast_mul_eq, Int.ofNat_sub h4bt_le]
    simp only [natCast_add_eq, natCast_mul_eq]; grind
  have hB0_Q0_eq : (lhs0_num : Int) - Q0 * D = s * t * bq := by
    rw [hlhs0_cast, hD_cast, hQ0_eq]; dsimp only [D1, bq]; grind
  have hB0_Qa_eq : (lhs0_num : Int) - Qa * D = t * ba := by
    rw [hlhs0_cast, hD_cast, hQa_eq]; dsimp only [D1, ba]; grind
  have hS_pos : 0 < S_num := by
    have : (0 : Int) < S_num := by rw [hS_cast]; exact Int.mul_pos (Int.ofNat_lt.mpr hs_pos) (Int.lt_of_lt_of_le (by decide) hS1_pos)
    exact Int.ofNat_lt.mp this
  have hDa_St : D ≤ S_num * t := by
    have h1 := int_D_le_St D S_num t D1 S1 s (Int.natCast_nonneg t) hD_cast hS_cast htail
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h1)
  have hQ0_lt : Q0 * D < lhs0_num := by
    have : (0 : Int) < (s : Int) * t * bq := Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs_pos) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2))) (Int.lt_of_lt_of_le (by decide) hbqt)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp (hB0_Q0_eq ▸ this))
  have hQa_lt : Qa * D < lhs0_num := by
    have : (0 : Int) < (t : Int) * ba := Int.mul_pos (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2)) (Int.lt_of_lt_of_le (by decide) hbat)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp (hB0_Qa_eq ▸ this))
  have hmax_lt : max Q0 Qa * D < lhs0_num := by
    by_cases hm : Q0 ≤ Qa
    · rw [Nat.max_eq_right hm]; exact hQa_lt
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)]; exact hQ0_lt
  refine ⟨hD_pos, hQ0_lt, hwj, hS_pos, hDa_St, hmax_lt, ?_⟩
  have hhat_s : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm)) -
      (s : Int) * UB * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2) := by
    have h1 := int_scale_h_le s 48 Mt1 ba UB 1 (W + 8 * dt3) D1 (Int.natCast_nonneg s) (by simpa only [Int.mul_one] using hhat)
    dsimp only [ba, D1] at h1; grind
  have hhqt_s : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2) * t - (4 * b2 * dm - 4 * b2)) -
      1 * (UB : Int) * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2) := hhqt
  have hgt_1 : 0 ≤ 1 * (s : Int) * (4 * dmm * t - 4 * b2 * 1) * W -
      4 * 1 * (6 * t * (4 * (b2 : Int) * t - 4 * b2 * 1) - 2 * 1 * (2 * s) * (4 * dmm * t - 4 * b2 * 1)) := by
    simpa only [Int.one_mul, Int.mul_one] using hgt
  have hhat_s1 : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) * t - (4 * s * b2 * dm - 4 * b2 * dm) * 1) -
      (s : Int) * UB * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2 * 1) := by
    simpa only [Int.one_mul, Int.mul_one] using hhat_s
  have hhqt_s1 : 0 ≤ 12 * 4 * (s : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2) * t - (4 * b2 * dm - 4 * b2) * 1) -
      1 * (UB : Int) * 1 * (W + 2 * 4 * dt3) * (4 * b2 * t - 4 * b2 * 1) := by
    simpa only [Int.one_mul, Int.mul_one] using hhqt_s
  have ht_pos_i : (0 : Int) < t := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) ht2)
  have hs_pos_i : (0 : Int) < s := Int.ofNat_lt.mpr hs_pos
  have hUB_pos_i : (0 : Int) < UB := Int.ofNat_lt.mpr hUB_pos
  have hMt1_pos_i : (1 : Int) ≤ Mt1 := Int.ofNat_le.mpr hMt1_pos
  have hW_nn : (0 : Int) ≤ W := Int.natCast_nonneg W
  have h4b2_nn : (0 : Int) ≤ 6 * (4 : Int) * 1 * (4 * b2) := Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.natCast_nonneg b2))
  have hD_pos_i : (0 : Int) < D := Int.ofNat_lt.mpr hD_pos
  have hS_pos_i : (0 : Int) < S_num := Int.ofNat_lt.mpr hS_pos
  have hdt_lt_i : (2 : Int) * dt < dt3 := by
    have := Int.ofNat_lt.mpr hdt_lt; simp only [natCast_mul_eq] at this; exact this
  have h_le_ts : (t : Int) ≤ t * 1 := by rw [Int.mul_one]; exact Int.le_refl _
  have h_le_ss : (1 : Int) * s ≤ 1 * s := Int.le_refl _
  have h_le_2s : 2 * (s : Int) ≤ 2 * s := Int.le_refl _
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    have h4D_6D : 4 * D * S_num ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (2 * D) (Nat.le_of_lt hlow); grind
    simp only [natCast_add_eq, natCast_mul_eq, Int.ofNat_sub h4D_6D]
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = t * ba := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]; exact hB0_Qa_eq
      have hBdef : (s : Int) * t * ba ≤ s * B0_num := by rw [hB0_eq_i]; grind
      have hbridge := case3_lowS_bridge D S_num B0_num t t t 1 (4 * b2) (4 * b2) (4 * dmm) (4 * b2)
        ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) (4 * s * b2 * dm - 4 * b2 * dm) 4 s (2 * s) W Mt1 UB 1 dt3 s 1 dt s ba
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hs_pos_i hMt1_pos_i hs_pos_i h4b2_nn hW_nn
        hD_cast hS_cast hD_pos_i hS_pos_i (Int.le_refl _) h_le_ss hBdef rfl
        (Int.le_trans (by decide) hbat) hgt hgt_1 hhat_s hhat_s1 hdt_lt_i
      rw [hU_ub]; grind
    · have hB0_eq_i : (B0_num : Int) = s * t * bq := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]; exact hB0_Q0_eq
      have hBdef : (s : Int) * t * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; grind
      have hbridge := case3_lowS_bridge D S_num B0_num t t t 1 (4 * b2) (4 * b2) (4 * dmm) (4 * b2)
        ((b2 : Int) * dp + dmm * dmm - 4 * b2) (4 * b2 * dm - 4 * b2) 4 s (2 * s) W Mt1 UB 1 dt3 s 1 dt 1 bq
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hs_pos_i hMt1_pos_i (by decide) h4b2_nn hW_nn
        hD_cast hS_cast hD_pos_i hS_pos_i (Int.le_refl _) h_le_ss hBdef rfl
        (Int.le_trans (by decide) hbqt) hgt hgt_1 hhqt_s hhqt_s1 hdt_lt_i
      rw [hU_ub]; grind
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    simp only [natCast_mul_eq]
    have h3D_2S : 3 * (D : Int) ≤ 2 * S_num := by
      have := Int.ofNat_le.mpr (Nat.le_of_not_lt hlow); simp only [natCast_mul_eq] at this; exact this
    by_cases hm : Q0 ≤ Qa
    · have hB0_eq_i : (B0_num : Int) = t * ba := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub (Nat.le_of_lt hQa_lt)]; simp only [natCast_mul_eq]; exact hB0_Qa_eq
      have hBdef : (s : Int) * t * ba ≤ s * B0_num := by rw [hB0_eq_i]; grind
      have hbridge := case3_highS_of_h D S_num B0_num t t t 1 (4 * b2) (4 * b2)
        ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * dm) (4 * s * b2 * dm - 4 * b2 * dm) 4 s W Mt1 UB 1 dt3 s 1 dt s ba
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hMt1_pos_i hs_pos_i hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide) hbat) h3D_2S h_le_ss hBdef rfl
        hhat_s hhat_s1 hdt_lt_i
      rw [hU_ub]; grind
    · have hB0_eq_i : (B0_num : Int) = s * t * bq := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub (Nat.le_of_lt hQ0_lt)]; simp only [natCast_mul_eq]; exact hB0_Q0_eq
      have hBdef : (s : Int) * t * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; grind
      have hbridge := case3_highS_of_h D S_num B0_num t t t 1 (4 * b2) (4 * b2)
        ((b2 : Int) * dp + dmm * dmm - 4 * b2) (4 * b2 * dm - 4 * b2) 4 s W Mt1 UB 1 dt3 s 1 dt 1 bq
        (by decide) h_le_ts (Int.le_refl _) ht_pos_i (by decide) hs_pos_i hUB_pos_i (by decide)
        (by decide) hMt1_pos_i (by decide) hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide) hbqt) h3D_2S h_le_ss hBdef rfl
        hhqt_s hhqt_s1 hdt_lt_i
      rw [hU_ub]; grind

theorem case3_43_4_regimeB_r2_eps1
    (k p dt e3 t s ℓ M w dm u : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hu : p + 1 + u = 3 * M) (hℓM : ℓ = 2 + M) (htM : t < M)
    (hdm_pos : 1 ≤ dm) (heps_eq : dm % 2 = 1) :
    let m0 := (dm + 1) / 2
    let eps := 2 * m0 - dm
    let b2 := M - eps
    let D := 4 * b2 * t * (t - 1)
    let S_num := 4 * s * (t * (dm - eps) - b2)
    let lhs0_num := s * (t * t * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * t * dm)
    let Q0 := s
    let Qa := dm
    let B0_num := lhs0_num - max Q0 Qa * D
    let U_gap := ℓ - 1 - dm
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ t * dm ∧
    0 < S_num ∧ D ≤ S_num * t ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) + 4 * D * S_num * dt) < 12 * S_num * (M - t + 1) * B0_num
     else U_gap * D * D * dt < 2 * S_num * (M - t + 1) * B0_num) := by
  intro m0 eps b2 D S_num lhs0_num Q0 Qa B0_num U_gap
  have heps_v : eps = 1 := by dsimp only [m0, eps]; omega
  let zp := 4 * p - 43 * k
  have hzp : 4 * p = 43 * k + zp := by omega
  let Mt := M - t
  let Mt1 := Mt + 1
  let UB := u + 2
  let dt3 := 2 * dt + 3
  let W := 5 * u + 2 * dt + 16 * e3 + zp + 12
  let Wdt := W + 8 * dt3
  let tmS17 := 17 * (t - 1)
  have hMt_eq : t + Mt = M := by dsimp only [Mt]; omega
  have hb2_eq : b2 + 1 = M := by dsimp only [b2]; rw [heps_v]; omega
  let dp := dm + eps
  let dmm := dm - eps
  have heps_sub : 1 ≤ dm := by omega
  have hdp_eq : dp = dm + 1 := by dsimp only [dp]; rw [heps_v]
  have hdmm_eq : dmm + 1 = dm := by dsimp only [dmm]; rw [heps_v]; omega
  have hS_eq : S_num = s * (4 * (t * dmm - b2)) := by dsimp only [S_num, dmm]; rw [heps_v, Nat.mul_assoc, Nat.mul_left_comm 4 s]
  have hlhs0_eq : lhs0_num = s * (t * t * (b2 * dp + dmm * dmm) - 4 * b2 * t * dm) := rfl
  exact case3_43_4_regimeB_r2_eps1_core
    k p dt e3 t s ℓ M w dm u b2 dp dmm zp Mt Mt1 UB dt3 W Wdt tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap
    hp ht ht2 hs hℓ h2M hw hdm hu hℓM htM hdm_pos hzp hb2_eq hdp_eq hdmm_eq heps_sub
    hMt_eq rfl rfl rfl rfl rfl rfl rfl hS_eq hlhs0_eq rfl rfl rfl rfl


theorem case3_43_4_regimeB_eps0_C1_halo
    (k x0 u dt e3 zp t s dm Mt1 sMB UB v dt3 b2 _a _b WR WRdt : Nat)
    (h17k : 17 * k = 12 * x0 + 4 * u + 24 * dt + 12 * e3 + zp + 40)
    (hC1 : u ≤ x0) (hv_eq : v = x0 + 2)
    (ha_eq : _a = x0 - u) (hb_eq : _b = u)
    (hWR_eq : WR = 6 * v + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 0)
    (hWRdt_eq : WRdt = WR + 8 * dt3) (hdt3_eq : dt3 = 2 * dt + 3)
    (h_B0_t : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t)
    (h_B0_s : 36 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s)
    (h_B0_dm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm)
    (h_B0_Mt1 : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1)
    (h_B0_sMB : 55 * x0 + 24 * u + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB)
    (h_B0_vB : 1 * x0 + 0 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (h_B0_UB : 1 * x0 + 1 * u + 0 * dt + 0 * e3 + 0 * zp + 3 = UB)
    (h_B0_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * b2)
    : 0 ≤ 48 * (Mt1 : Int) * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * sMB) -
        (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) - UB * v * (WR + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) := by
  let D1_lo : Int := 4 * b2 * (t * sMB) - 4 * b2 * (2 * s)
  let ba_lo : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)
  obtain ⟨h_rx0_c1, h_ru_c1⟩ := reparam_C1 x0 u _a _b hC1 ha_eq hb_eq
  have h_WR_x0_c1 : 6 * x0 + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 12 = WR := mk_WR_x0 6 5 2 16 1 0 x0 u dt e3 zp v WR hv_eq hWR_eq
  have h_WRdt_x0_c1 : 6 * x0 + 5 * u + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := mk_WRdt_x0 6 5 2 16 1 12 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_c1 hWRdt_eq hdt3_eq
  have h_B0_C1_Mt1 : 19 * _a + 31 * _b + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 19 31 86 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_Mt1
  have h_B0_C1_UB : 1 * _a + 2 * _b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB := subcone_lin_5 1 1 0 0 0 3 1 2 3 1 1 0 1 0 x0 u _a _b dt e3 zp (UB) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_UB
  have h_B0_C1_WRdt : 6 * _a + 11 * _b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := subcone_lin_5 6 5 18 16 1 36 6 11 36 1 1 0 1 0 x0 u _a _b dt e3 zp (WRdt) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_WRdt_x0_c1
  have h_B0_C1_b2 : 43 * _a + 63 * _b + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * b2 := subcone_lin_5 43 20 86 43 5 149 43 63 149 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * b2) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_b2
  have h_B0_C1_dm : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 43 46 132 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dm) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_dm
  have h_B0_C1_s : 36 * _a + 48 * _b + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s := subcone_lin_5 36 12 55 19 3 120 36 48 120 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * s) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_s
  have h_B0_C1_sMB : 55 * _a + 79 * _b + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 55 79 206 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_sMB
  have h_B0_C1_t : 24 * _a + 32 * _b + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t := subcone_lin_5 24 8 31 24 2 80 24 32 80 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * t) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_t
  have h_B0_C1_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 0 1 0 x0 u _a _b dt e3 zp (v) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B0_vB
  by_cases hsh0 : 1 ≤ _a
  · let _as := _a - 1
    have hs_sh0 : _a = _as + 1 := (Nat.sub_add_cancel hsh0).symm
    have hc := cert_B0_C1sh0_halo _as _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v (sh_5_0 19 31 55 19 3 86 105 _a _as 1 _b dt e3 zp (17 * Mt1) (by decide) hs_sh0 h_B0_C1_Mt1) (sh_5_0 1 2 0 0 0 3 4 _a _as 1 _b dt e3 zp UB (by decide) hs_sh0 h_B0_C1_UB) (sh_5_0 6 11 18 16 1 36 42 _a _as 1 _b dt e3 zp WRdt (by decide) hs_sh0 h_B0_C1_WRdt) (sh_5_0 43 63 86 43 5 149 192 _a _as 1 _b dt e3 zp (17 * b2) (by decide) hs_sh0 h_B0_C1_b2) (sh_5_0 43 46 86 43 5 132 175 _a _as 1 _b dt e3 zp (17 * dm) (by decide) hs_sh0 h_B0_C1_dm) (sh_5_0 36 48 55 19 3 120 156 _a _as 1 _b dt e3 zp (17 * s) (by decide) hs_sh0 h_B0_C1_s) (sh_5_0 55 79 110 38 6 206 261 _a _as 1 _b dt e3 zp (17 * sMB) (by decide) hs_sh0 h_B0_C1_sMB) (sh_5_0 24 32 31 24 2 80 104 _a _as 1 _b dt e3 zp (17 * t) (by decide) hs_sh0 h_B0_C1_t) (sh_5_0 1 1 0 0 0 2 3 _a _as 1 _b dt e3 zp v (by decide) hs_sh0 h_B0_C1_vB)
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
      rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  · by_cases hsh1 : 1 ≤ _b
    · let _bs := _b - 1
      have hs_sh1 : _b = _bs + 1 := (Nat.sub_add_cancel hsh1).symm
      have hc := cert_B0_C1sh1_halo _a _bs dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v (sh_5_1 19 31 55 19 3 86 117 _a _b _bs 1 dt e3 zp (17 * Mt1) (by decide) hs_sh1 h_B0_C1_Mt1) (sh_5_1 1 2 0 0 0 3 5 _a _b _bs 1 dt e3 zp UB (by decide) hs_sh1 h_B0_C1_UB) (sh_5_1 6 11 18 16 1 36 47 _a _b _bs 1 dt e3 zp WRdt (by decide) hs_sh1 h_B0_C1_WRdt) (sh_5_1 43 63 86 43 5 149 212 _a _b _bs 1 dt e3 zp (17 * b2) (by decide) hs_sh1 h_B0_C1_b2) (sh_5_1 43 46 86 43 5 132 178 _a _b _bs 1 dt e3 zp (17 * dm) (by decide) hs_sh1 h_B0_C1_dm) (sh_5_1 36 48 55 19 3 120 168 _a _b _bs 1 dt e3 zp (17 * s) (by decide) hs_sh1 h_B0_C1_s) (sh_5_1 55 79 110 38 6 206 285 _a _b _bs 1 dt e3 zp (17 * sMB) (by decide) hs_sh1 h_B0_C1_sMB) (sh_5_1 24 32 31 24 2 80 112 _a _b _bs 1 dt e3 zp (17 * t) (by decide) hs_sh1 h_B0_C1_t) (sh_5_1 1 1 0 0 0 2 3 _a _b _bs 1 dt e3 zp v (by decide) hs_sh1 h_B0_C1_vB)
      have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
        rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
      exact int_unscale 24137569 (by decide) 0 _ h1
    · by_cases hsh2 : 1 ≤ dt
      · let dts := dt - 1
        have hs_sh2 : dt = dts + 1 := (Nat.sub_add_cancel hsh2).symm
        have hc := cert_B0_C1sh2_halo _a _b dts e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v (sh_5_2 19 31 55 19 3 86 141 _a _b dt dts 1 e3 zp (17 * Mt1) (by decide) hs_sh2 h_B0_C1_Mt1) (sh_5_2 1 2 0 0 0 3 3 _a _b dt dts 1 e3 zp UB (by decide) hs_sh2 h_B0_C1_UB) (sh_5_2 6 11 18 16 1 36 54 _a _b dt dts 1 e3 zp WRdt (by decide) hs_sh2 h_B0_C1_WRdt) (sh_5_2 43 63 86 43 5 149 235 _a _b dt dts 1 e3 zp (17 * b2) (by decide) hs_sh2 h_B0_C1_b2) (sh_5_2 43 46 86 43 5 132 218 _a _b dt dts 1 e3 zp (17 * dm) (by decide) hs_sh2 h_B0_C1_dm) (sh_5_2 36 48 55 19 3 120 175 _a _b dt dts 1 e3 zp (17 * s) (by decide) hs_sh2 h_B0_C1_s) (sh_5_2 55 79 110 38 6 206 316 _a _b dt dts 1 e3 zp (17 * sMB) (by decide) hs_sh2 h_B0_C1_sMB) (sh_5_2 24 32 31 24 2 80 111 _a _b dt dts 1 e3 zp (17 * t) (by decide) hs_sh2 h_B0_C1_t) (sh_5_2 1 1 0 0 0 2 2 _a _b dt dts 1 e3 zp v (by decide) hs_sh2 h_B0_C1_vB)
        have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
          rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
        exact int_unscale 24137569 (by decide) 0 _ h1
      · by_cases hsh3 : 1 ≤ e3
        · let e3s := e3 - 1
          have hs_sh3 : e3 = e3s + 1 := (Nat.sub_add_cancel hsh3).symm
          have hc := cert_B0_C1sh3_halo _a _b dt e3s zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v (sh_5_3 19 31 55 19 3 86 105 _a _b dt e3 e3s 1 zp (17 * Mt1) (by decide) hs_sh3 h_B0_C1_Mt1) (sh_5_3 1 2 0 0 0 3 3 _a _b dt e3 e3s 1 zp UB (by decide) hs_sh3 h_B0_C1_UB) (sh_5_3 6 11 18 16 1 36 52 _a _b dt e3 e3s 1 zp WRdt (by decide) hs_sh3 h_B0_C1_WRdt) (sh_5_3 43 63 86 43 5 149 192 _a _b dt e3 e3s 1 zp (17 * b2) (by decide) hs_sh3 h_B0_C1_b2) (sh_5_3 43 46 86 43 5 132 175 _a _b dt e3 e3s 1 zp (17 * dm) (by decide) hs_sh3 h_B0_C1_dm) (sh_5_3 36 48 55 19 3 120 139 _a _b dt e3 e3s 1 zp (17 * s) (by decide) hs_sh3 h_B0_C1_s) (sh_5_3 55 79 110 38 6 206 244 _a _b dt e3 e3s 1 zp (17 * sMB) (by decide) hs_sh3 h_B0_C1_sMB) (sh_5_3 24 32 31 24 2 80 104 _a _b dt e3 e3s 1 zp (17 * t) (by decide) hs_sh3 h_B0_C1_t) (sh_5_3 1 1 0 0 0 2 2 _a _b dt e3 e3s 1 zp v (by decide) hs_sh3 h_B0_C1_vB)
          have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
            rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
          exact int_unscale 24137569 (by decide) 0 _ h1
        · by_cases hsh4 : 1 ≤ zp
          · let zps := zp - 1
            have hs_sh4 : zp = zps + 1 := (Nat.sub_add_cancel hsh4).symm
            have hc := cert_B0_C1sh4_halo _a _b dt e3 zps (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v (sh_5_4 19 31 55 19 3 86 89 _a _b dt e3 zp zps 1 (17 * Mt1) (by decide) hs_sh4 h_B0_C1_Mt1) (sh_5_4 1 2 0 0 0 3 3 _a _b dt e3 zp zps 1 UB (by decide) hs_sh4 h_B0_C1_UB) (sh_5_4 6 11 18 16 1 36 37 _a _b dt e3 zp zps 1 WRdt (by decide) hs_sh4 h_B0_C1_WRdt) (sh_5_4 43 63 86 43 5 149 154 _a _b dt e3 zp zps 1 (17 * b2) (by decide) hs_sh4 h_B0_C1_b2) (sh_5_4 43 46 86 43 5 132 137 _a _b dt e3 zp zps 1 (17 * dm) (by decide) hs_sh4 h_B0_C1_dm) (sh_5_4 36 48 55 19 3 120 123 _a _b dt e3 zp zps 1 (17 * s) (by decide) hs_sh4 h_B0_C1_s) (sh_5_4 55 79 110 38 6 206 212 _a _b dt e3 zp zps 1 (17 * sMB) (by decide) hs_sh4 h_B0_C1_sMB) (sh_5_4 24 32 31 24 2 80 82 _a _b dt e3 zp zps 1 (17 * t) (by decide) hs_sh4 h_B0_C1_t) (sh_5_4 1 1 0 0 0 2 2 _a _b dt e3 zp zps 1 v (by decide) hs_sh4 h_B0_C1_vB)
            have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1
          · exfalso
            have _ha0 : _a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh0))
            have _hb0 : _b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh1))
            have _hdt0 : dt = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh2))
            have _he30 : e3 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh3))
            have _hzp0 : zp = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh4))
            have _hu0 : u = 0 := hb_eq ▸ _hb0
            have _hx0 : x0 = 0 := by rw [_hu0, Nat.sub_zero] at ha_eq; rw [← ha_eq, _ha0]
            rw [_hx0, _hu0, _hdt0, _he30, _hzp0] at h17k
            have hmod := congrArg (· % 17) h17k; rw [Nat.mul_mod_right] at hmod; exact absurd hmod (by decide)

theorem case3_43_4_regimeB_eps0_from_ep
    (t s w dm dt j r' s' α b2 v Mt1 UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'pos : 0 < s') (hUB_pos : 0 < UB)
    (hs_add : s = Mt1 + v) (hs'_add : s' = Mt1 + α) (_hb2_pos : 1 ≤ b2) (_hdm_pos : 1 ≤ dm)
    (hMt1_pos : 1 ≤ Mt1) (hdt_lt : 2 * dt < dt3) (hU_ub : U_gap = UB)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dm + dm * dm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm) (hα_eq : α + 1 = r')
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hD_pos : 0 < D)
    (hD1t_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2)
    (hS1t_pos : (1 : Int) ≤ 4 * dm * t - 4 * b2)
    (hbqt_pos : (1 : Int) ≤ ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v))
    (hbat_pos : (1 : Int) ≤ ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm))
    (htailt : 0 ≤ (s : Int) * (4 * dm * t - 4 * b2) - (4 * b2 * t - 4 * b2) * v)
    (jn jd : Nat) (hjd_pos : 0 < jd) (hjlo : jn ≤ j * jd)
    (rden Zp : Nat) (hrden_pos : 0 < rden) (hZp_le : Zp ≤ 2 * s') (hs'r : α * rden ≤ v * s') (W : Nat)
    (hD1lo : 1 ≤ (4 : Int) * b2 * jn - 4 * b2 * jd)
    (hS1lo : 1 ≤ (4 : Int) * dm * jn - 4 * b2 * jd)
    (hwjlo : (w : Int) * jd ≤ jn * dm)
    (hbqlo : 1 ≤ ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * jn - (4 * b2 * dm - 4 * b2 * v) * jd)
    (hbalo : 1 ≤ ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * jn - (4 * s * b2 * dm - 4 * b2 * v * dm) * jd)
    (htaillo : 0 ≤ (s : Int) * (4 * dm * jn - 4 * b2 * jd) - (4 * b2 * jn - 4 * b2 * jd) * v)
    (hgt : 0 ≤ (rden : Int) * (4 * dm * t - 4 * b2) * W - 4 * v * (6 * t * (4 * b2 * t - 4 * b2) - 2 * Zp * (4 * dm * t - 4 * b2)))
    (hglo : 0 ≤ (jd : Int) * rden * (4 * dm * jn - 4 * b2 * jd) * W -
        4 * v * (6 * jn * (4 * b2 * jn - 4 * b2 * jd) - 2 * jd * Zp * (4 * dm * jn - 4 * b2 * jd)))
    (hhqt : 0 ≤ 48 * (rden : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)) - UB * v * (W + 8 * dt3) * (4 * b2 * t - 4 * b2))
    (hhqlo : 0 ≤ 48 * (rden : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * jn - (4 * b2 * dm - 4 * b2 * v) * jd) -
        UB * v * (W + 8 * dt3) * (4 * b2 * jn - 4 * b2 * jd))
    (hhat : 0 ≤ 48 * (rden : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)) - s * UB * v * (W + 8 * dt3) * (4 * b2 * t - 4 * b2))
    (hhalo : 0 ≤ 48 * (rden : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * jn - (4 * s * b2 * dm - 4 * b2 * v * dm) * jd) -
        s * UB * v * (W + 8 * dt3) * (4 * b2 * jn - 4 * b2 * jd)) :
    w ≤ j * dm ∧ 0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  let D1 : Int := 4 * b2 * j - 4 * b2
  let S1 : Int := 4 * dm * j - 4 * b2
  let bq : Int := ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * j - (4 * b2 * dm - 4 * b2 * v)
  let ba : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * j - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have hjd_i : (0 : Int) < jd := Int.ofNat_lt.mpr hjd_pos
  have hjlo_i : (jn : Int) ≤ j * jd := by
    have := Int.ofNat_le.mpr hjlo; simp only [natCast_mul_eq] at this; exact this
  have hjt_i : (j : Int) ≤ t := Int.ofNat_le.mpr hjt
  have hw_jdm : w ≤ j * dm := by
    have hdm_nn : (0 : Int) ≤ dm := Int.natCast_nonneg dm
    have hj1 := Int.mul_le_mul_of_nonneg_right hjlo_i hdm_nn
    have h1 : (w : Int) * jd ≤ (j * jd) * dm := Int.le_trans hwjlo hj1
    have h2 : (jd : Int) * w ≤ jd * (j * dm) := by grind
    have h3 := int_unscale jd hjd_i w (j * dm) h2
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h3)
  have hD1_ge : (1 : Int) ≤ D1 := by
    have h := linear_pos_interp (4 * b2) (4 * b2) jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hD1t_pos)
    dsimp only [D1]; grind
  have hS1_ge : (1 : Int) ≤ S1 := by
    have h := linear_pos_interp (4 * dm) (4 * b2) jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hS1t_pos)
    dsimp only [S1]; grind
  have hb2j_dmm : b2 ≤ j * dm := by
    have : (4 : Int) * b2 ≤ 4 * (j * dm) := by dsimp only [S1] at hS1_ge; grind
    have := int_unscale 4 (by decide) b2 (j * dm) (by grind)
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact this)
  have hS_cast : (S_num : Int) = (s' : Int) * S1 := by
    rw [hS_eq, natCast_mul_eq, natCast_mul_eq, Int.ofNat_sub hb2j_dmm, natCast_mul_eq]
    dsimp only [S1]; grind
  have hS_pos : 0 < S_num := by
    have : (0 : Int) < S_num := by rw [hS_cast]; exact Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.lt_of_lt_of_le (by decide) hS1_ge)
    exact Int.ofNat_lt.mp this
  have hD_cast : (D : Int) = (j : Int) * D1 := int_D_b2_cast D b2 j (Nat.le_trans (by decide : 1 ≤ 2) hj2) hD_eq
  have htail_j : 0 ≤ (s : Int) * S1 - D1 * v := by
    have h := linear_nonneg_interp (4 * (s : Int) * dm - 4 * b2 * v) (4 * (s : Int) * b2 - 4 * b2 * v)
      jn jd t j hjd_i hjlo_i hjt_i (by grind) (by grind)
    dsimp only [S1, D1]; grind
  have hs_c : (s : Int) = Mt1 + v := by rw [hs_add, natCast_add_eq]
  have hs'_c : (s' : Int) = Mt1 + α := by rw [hs'_add, natCast_add_eq]
  have hs_pos_nat : 0 < s := by rw [hs_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hv_pos_nat : 0 < v := Nat.lt_of_lt_of_le hα_pos hα_le_v
  have hj_pos_nat : 0 < j := Nat.lt_of_lt_of_le (by decide : 0 < 2) hj2
  have hDa_Sj : D * α ≤ S_num * j := by
    have h1 : D1 * v ≤ (s : Int) * S1 := Int.sub_nonneg.mp htail_j
    have h2 : D1 * (v * α) ≤ (s * α : Int) * S1 := by
      have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α); grind
    have hαs : (s * α : Int) ≤ v * s' := by
      have hid : (v : Int) * s' - s * α = Mt1 * (v - α) := by grind
      have hnn : (0 : Int) ≤ Mt1 * ((v : Int) - α) := Int.mul_nonneg (Int.natCast_nonneg Mt1) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
      exact Int.sub_nonneg.mp (hid ▸ hnn)
    have h3 : (s * α : Int) * S1 ≤ (v * s') * S1 := Int.mul_le_mul_of_nonneg_right hαs (Int.le_trans (by decide : (0 : Int) ≤ 1) hS1_ge)
    have h4 : (v : Int) * (D1 * α) ≤ v * (s' * S1) := by grind
    have h5 := int_unscale v (Int.ofNat_lt.mpr hv_pos_nat) (D1 * α) (s' * S1) h4
    have h5m := Int.mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg j)
    have h6 : (D : Int) * α ≤ S_num * j := by rw [hD_cast, hS_cast]; grind
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h6)
  have hbq_ge : (1 : Int) ≤ bq := by
    have h := linear_pos_interp ((b2 : Int) * dm + dm * dm - 4 * b2 * v) (4 * b2 * dm - 4 * b2 * v)
      jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hbqt_pos)
    dsimp only [bq]; grind
  have hba_ge : (1 : Int) ≤ ba := by
    have h := linear_pos_interp ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) (4 * s * b2 * dm - 4 * b2 * v * dm)
      jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hbat_pos)
    dsimp only [ba]; grind
  have h4bj_le : 4 * b2 * j * dm ≤ j * j * (b2 * dm + dm * dm) := by
    have hid : (j : Int) * j * (b2 * dm + dm * dm) - 4 * b2 * j * dm = j * bq + j * 4 * b2 * v * (j - 1) := by
      dsimp only [bq]; grind
    have ht1 : (0 : Int) ≤ j * bq := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_trans (by decide : (0 : Int) ≤ 1) hbq_ge)
    have ht2p : (0 : Int) ≤ j * 4 * b2 * v * (j - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.natCast_nonneg b2)) (Int.natCast_nonneg v))
        (Int.sub_nonneg.mpr (Int.ofNat_le.mpr (Nat.le_trans (by decide : 1 ≤ 2) hj2)))
    have hle_i : (4 * b2 * j * dm : Int) ≤ j * j * (b2 * dm + dm * dm) := Int.sub_nonneg.mp (hid ▸ Int.add_nonneg ht1 ht2p)
    exact Int.ofNat_le.mp (by simp only [natCast_add_eq, natCast_mul_eq] at hle_i ⊢; exact hle_i)
  have hlhs0_cast : (lhs0_num : Int) = (s' : Int) * (j * j * (b2 * dm + dm * dm) - 4 * b2 * j * dm) := by
    rw [hlhs0_eq, natCast_mul_eq, Int.ofNat_sub h4bj_le]
    simp only [natCast_add_eq, natCast_mul_eq]; grind
  have hB0_Q0_ge : (s' : Int) * j * bq ≤ (lhs0_num : Int) - Q0 * D := by
    rw [hlhs0_cast, hD_cast]
    have hQ0_c : (Q0 : Int) = (s' : Int) * α := by rw [hQ0_eq, ← hα_eq, Nat.add_sub_cancel, natCast_mul_eq]
    rw [hQ0_c]
    have hnonneg : (0 : Int) ≤ (s' : Int) * j * D1 * ((v : Int) - α) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg s') (Int.natCast_nonneg j)) (Int.le_trans (by decide : (0 : Int) ≤ 1) hD1_ge))
        (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
    dsimp only [D1, bq] at *; grind
  have hB0_Qa_eq : (s : Int) * ((lhs0_num : Int) - Qa * D) = (s' : Int) * j * ba + D * Mt1 * (v - α) * dm := by
    rw [hlhs0_cast, hD_cast]
    have hQa_c : (Qa : Int) = (α : Int) * dm := by rw [hQa_eq, natCast_mul_eq]
    rw [hQa_c]
    dsimp only [D1, ba]; grind
  have hQ0_lt : Q0 * D < lhs0_num := by
    have h0pos : (0 : Int) < (s' : Int) * j * bq :=
      Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr hj_pos_nat)) (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hbq_ge)
    have hdiff : (0 : Int) < (lhs0_num : Int) - Q0 * D := Int.lt_of_lt_of_le h0pos hB0_Q0_ge
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp hdiff)
  have hQa_lt : Qa * D < lhs0_num := by
    have h1 : (0 : Int) < (s' : Int) * j * ba :=
      Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr hj_pos_nat)) (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hba_ge)
    have h2 : (0 : Int) ≤ (D : Int) * Mt1 * (v - α) * dm :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg Mt1))
        (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.natCast_nonneg dm)
    have h3 : (0 : Int) < (s : Int) * ((lhs0_num : Int) - Qa * D) := by rw [hB0_Qa_eq]; exact Int.add_pos_of_pos_of_nonneg h1 h2
    have h4 := int_lt_unscale s (Int.ofNat_lt.mpr hs_pos_nat) 0 ((lhs0_num : Int) - Qa * D) (by grind)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp h4)
  have hmax_lt : max Q0 Qa * D < lhs0_num := by
    by_cases hm : Q0 ≤ Qa
    · rw [Nat.max_eq_right hm]; exact hQa_lt
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)]; exact hQ0_lt
  have hmax_le : max Q0 Qa * D ≤ lhs0_num := Nat.le_of_lt hmax_lt
  refine ⟨hw_jdm, hS_pos, hDa_Sj, hmax_lt, ?_⟩
  have hB0_pos_nat : 0 < B0_num := by rw [hB0_eq]; exact Nat.sub_pos_of_lt hmax_lt
  have hj_pos_i : (0 : Int) < j := Int.ofNat_lt.mpr hj_pos_nat
  have hα_pos_i : (0 : Int) < α := Int.ofNat_lt.mpr hα_pos
  have hs'pos_i : (0 : Int) < s' := Int.ofNat_lt.mpr hs'pos
  have hUB_pos_i : (0 : Int) < UB := Int.ofNat_lt.mpr hUB_pos
  have hv_pos_i : (0 : Int) < v := Int.ofNat_lt.mpr hv_pos_nat
  have hrden_pos_i : (0 : Int) < rden := Int.ofNat_lt.mpr hrden_pos
  have hMt1_pos_i : (1 : Int) ≤ Mt1 := Int.ofNat_le.mpr hMt1_pos
  have hs_pos_i : (0 : Int) < s := Int.ofNat_lt.mpr hs_pos_nat
  have hW_nn : (0 : Int) ≤ W := Int.natCast_nonneg W
  have hvdc_nn : (0 : Int) ≤ 6 * 4 * v * (4 * b2) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg v)) (Int.mul_nonneg (by decide) (Int.natCast_nonneg b2))
  have hD_pos_i : (0 : Int) < D := Int.ofNat_lt.mpr hD_pos
  have hS_pos_i : (0 : Int) < S_num := Int.ofNat_lt.mpr hS_pos
  have hdt_lt_i : (2 : Int) * dt < dt3 := by
    have := Int.ofNat_lt.mpr hdt_lt; simp only [natCast_mul_eq] at this; exact this
  have hZp_le_i : (Zp : Int) ≤ 2 * s' := by
    have := Int.ofNat_le.mpr hZp_le; simp only [natCast_mul_eq] at this; exact this
  have hs'r_i : (α : Int) * rden ≤ v * s' := by
    have := Int.ofNat_le.mpr hs'r; simp only [natCast_mul_eq] at this; exact this
  have hS_cast' : (S_num : Int) = s' * (4 * (dm : Int) * j - 4 * b2) := by
    dsimp only [S1] at hS_cast; grind
  have hglo' : 0 ≤ (jd : Int) * rden * (4 * dm * jn - 4 * b2 * jd) * W -
      4 * v * (6 * jn * (4 * b2 * jn - 4 * b2 * jd) - 2 * jd * Zp * (4 * dm * jn - 4 * b2 * jd)) := hglo
  have hgt_U : 0 ≤ (rden : Int) * S1_t * W - 4 * v * (6 * t * D1_t - 2 * Zp * S1_t) := hgt
  have hhqt_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * bq_t - 1 * (UB : Int) * v * (W + 2 * 4 * dt3) * D1_t := by
    dsimp only [bq_t, D1_t]; grind
  have hhqlo_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * jn - (4 * b2 * dm - 4 * b2 * v) * jd) -
      1 * (UB : Int) * v * (W + 2 * 4 * dt3) * (4 * b2 * jn - 4 * b2 * jd) := by
    grind
  have hhat_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * ba_t - (s : Int) * (UB : Int) * v * (W + 2 * 4 * dt3) * D1_t := by
    dsimp only [ba_t, D1_t]; grind
  have hhalo_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * jn - (4 * s * b2 * dm - 4 * b2 * v * dm) * jd) -
      (s : Int) * (UB : Int) * v * (W + 2 * 4 * dt3) * (4 * b2 * jn - 4 * b2 * jd) := by
    grind
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    have h4D_6D : 4 * D * S_num ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (2 * D) (Nat.le_of_lt hlow); grind
    simp only [natCast_add_eq, natCast_mul_eq, Int.ofNat_sub h4D_6D]
    by_cases hm : Q0 ≤ Qa
    · have hQa_le : Qa * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_right Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub hQa_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * ba ≤ s * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * Mt1 * (v - α) * dm :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg Mt1))
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.natCast_nonneg dm)
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := hB0_Qa_eq; grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t jn jd (4 * b2) (4 * b2) (4 * dm) (4 * b2)
        ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) (4 * s * b2 * dm - 4 * b2 * v * dm)
        4 rden Zp W Mt1 UB v dt3 s' α dt s ba
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hrden_pos_i hMt1_pos_i hs_pos_i hvdc_nn hW_nn
        hD_cast hS_cast' hD_pos_i hS_pos_i hZp_le_i hs'r_i hBdef rfl
        (Int.le_trans (by decide : (0 : Int) ≤ 1) hba_ge) hgt_U hglo' hhat_U hhalo_U hdt_lt_i
      rw [hU_ub]; grind
    · have hQ0_le : Q0 * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub hQ0_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t jn jd (4 * b2) (4 * b2) (4 * dm) (4 * b2)
        ((b2 : Int) * dm + dm * dm - 4 * b2 * v) (4 * b2 * dm - 4 * b2 * v)
        4 rden Zp W Mt1 UB v dt3 s' α dt 1 bq
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hrden_pos_i hMt1_pos_i (by decide) hvdc_nn hW_nn
        hD_cast hS_cast' hD_pos_i hS_pos_i hZp_le_i hs'r_i hBdef rfl
        (Int.le_trans (by decide : (0 : Int) ≤ 1) hbq_ge) hgt_U hglo' hhqt_U hhqlo_U hdt_lt_i
      rw [hU_ub]; grind
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    simp only [natCast_mul_eq]
    have h3D_2S : 3 * (D : Int) ≤ 2 * S_num := by
      have := Int.ofNat_le.mpr (Nat.le_of_not_lt hlow); simp only [natCast_mul_eq] at this; exact this
    by_cases hm : Q0 ≤ Qa
    · have hQa_le : Qa * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_right Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub hQa_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * ba ≤ s * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * Mt1 * (v - α) * dm :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg Mt1))
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.natCast_nonneg dm)
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := hB0_Qa_eq; grind)
      have hbridge := case3_highS_of_h D S_num B0_num j t jn jd (4 * b2) (4 * b2)
        ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) (4 * s * b2 * dm - 4 * b2 * v * dm) 4 rden W Mt1 UB v dt3 s' α dt s ba
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hMt1_pos_i hs_pos_i hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide : (0 : Int) ≤ 1) hba_ge) h3D_2S hs'r_i hBdef rfl
        hhat_U hhalo_U hdt_lt_i
      rw [hU_ub]; grind
    · have hQ0_le : Q0 * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub hQ0_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      have hbridge := case3_highS_of_h D S_num B0_num j t jn jd (4 * b2) (4 * b2)
        ((b2 : Int) * dm + dm * dm - 4 * b2 * v) (4 * b2 * dm - 4 * b2 * v) 4 rden W Mt1 UB v dt3 s' α dt 1 bq
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hMt1_pos_i (by decide) hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide : (0 : Int) ≤ 1) hbq_ge) h3D_2S hs'r_i hBdef rfl
        hhqt_U hhqlo_U hdt_lt_i
      rw [hU_ub]; grind

theorem case3_43_4_regimeB_eps0_BrR
    (k dt e3 t s w dm j r' s' α b2 x0 u v zp _Mt Mt1 sMB UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap tmS17 : Nat)
    (h17k : 17 * k = 12 * x0 + 4 * u + 24 * dt + 12 * e3 + zp + 40)
    (hU_ub : U_gap = UB)
    (h_B0_t : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t)
    (h_B0_s : 36 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s)
    (h_B0_dm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm)
    (h_B0_w : 86 * x0 + 23 * u + 172 * dt + 86 * e3 + 10 * zp + 281 = 17 * w)
    (h_B0_Mt1 : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1)
    (h_B0_sMB : 55 * x0 + 24 * u + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB)
    (h_B0_vB : 1 * x0 + 0 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (h_B0_UB : 1 * x0 + 1 * u + 0 * dt + 0 * e3 + 0 * zp + 3 = UB)
    (_h_B0_dt3 : 0 * x0 + 0 * u + 2 * dt + 0 * e3 + 0 * zp + 3 = dt3)
    (h_B0_tmS : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS17)
    (h_B0_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * b2)
    (hts' : t * s' ≤ s * j) (hj2 : 2 ≤ j) (hjt : j ≤ t) (ht2 : 2 ≤ t)
    (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'pos : 0 < s') (hUB_pos : 0 < UB)
    (hs_add : s = Mt1 + v) (hs'_add : s' = Mt1 + α) (hsMB_eq : sMB = s + Mt1)
    (hb2_pos : 1 ≤ b2) (hdm_pos : 1 ≤ dm) (hMt1_pos : 1 ≤ Mt1) (hdt_lt : 2 * dt < dt3)
    (htmS17 : 17 * (t - 1) = tmS17) (hdt3_eq : dt3 = 2 * dt + 3) (hv_eq : v = x0 + 2)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dm + dm * dm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm) (hα_eq : α + 1 = r')
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hD_pos : 0 < D)
    (hD1t_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2)
    (hS1t_pos : (1 : Int) ≤ 4 * dm * t - 4 * b2)
    (hbqt_pos : (1 : Int) ≤ ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v))
    (hbat_pos : (1 : Int) ≤ ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm))
    (htailt : 0 ≤ (s : Int) * (4 * dm * t - 4 * b2) - (4 * b2 * t - 4 * b2) * v)
    (hBrR : v ≤ 2 * α) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have hs'2_ge : sMB ≤ 2 * s' := by
    rw [hsMB_eq, hs_add, hs'_add, Nat.add_right_comm, Nat.mul_add, Nat.two_mul Mt1]
    exact Nat.add_le_add_left hBrR (Mt1 + Mt1)
  have hjlo : t * sMB ≤ 2 * s * j := by
    have h1 := Nat.mul_le_mul_left t hs'2_ge
    have h2 := Nat.mul_le_mul_left 2 hts'
    grind
  have hαs_le : α * s ≤ v * s' := by
    have hs'_c : (s' : Int) = Mt1 + α := by rw [hs'_add, natCast_add_eq]
    have hs_c : (s : Int) = Mt1 + v := by rw [hs_add, natCast_add_eq]
    have hid : (v : Int) * s' - α * s = Mt1 * (v - α) := by grind
    have hnn : (0 : Int) ≤ Mt1 * ((v : Int) - α) := Int.mul_nonneg (Int.natCast_nonneg Mt1) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact Int.sub_nonneg.mp (hid ▸ hnn))
  have hsMB_2s' : sMB ≤ 2 * s' := hs'2_ge
  have hD1_lo : (1 : Int) ≤ 4 * b2 * (t * sMB) - 4 * b2 * (2 * s) := by
    have hc := cert_B0_BrR_D1 x0 u dt e3 zp (17 * b2) (17 * s) (17 * sMB) (17 * t) h_B0_b2 h_B0_s h_B0_sMB h_B0_t
    have h1 : (0 : Int) < 4913 * (4 * (b2 : Int) * (t * sMB) - 4 * b2 * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hS1_lo : (1 : Int) ≤ 4 * dm * (t * sMB) - 4 * b2 * (2 * s) := by
    have hc := cert_B0_BrR_S1 x0 u dt e3 zp (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) h_B0_b2 h_B0_dm h_B0_s h_B0_sMB h_B0_t
    have h1 : (0 : Int) < 4913 * (4 * (dm : Int) * (t * sMB) - 4 * b2 * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hwj_lo : (w : Int) * (2 * s) ≤ (t * sMB) * dm := by
    have hc := cert_B0_BrR_wj x0 u dt e3 zp (17 * dm) (17 * s) (17 * sMB) (17 * t) (17 * w) h_B0_dm h_B0_s h_B0_sMB h_B0_t h_B0_w
    have h1 : (4913 : Int) * ((w : Int) * (2 * s)) ≤ 4913 * ((t * sMB : Int) * dm) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 4913 (by decide) _ _ h1
  have hbq_lo : (1 : Int) ≤ ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s) := by
    have hc := cert_B0_BrR_bqlo x0 u dt e3 zp (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_b2 h_B0_dm h_B0_s h_B0_sMB h_B0_t h_B0_vB
    have h1 : (0 : Int) < 83521 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have hba_lo : (1 : Int) ≤ ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s) := by
    have hc := cert_B0_BrR_balo x0 u dt e3 zp (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_b2 h_B0_dm h_B0_s h_B0_sMB h_B0_t h_B0_vB
    have h1 : (0 : Int) < 1419857 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 1419857 (by decide) 0 _ h1
  have htail_lo : 0 ≤ (s : Int) * (4 * dm * (t * sMB) - 4 * b2 * (2 * s)) - (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) * v := by
    have hc := cert_B0_BrR_taillo x0 u dt e3 zp (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_b2 h_B0_dm h_B0_s h_B0_sMB h_B0_t h_B0_vB
    have h1 : (83521 : Int) * 0 ≤ 83521 * ((s : Int) * (4 * dm * (t * sMB) - 4 * b2 * (2 * s)) - (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) * v) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 83521 (by decide) 0 _ h1
  have hsubcone : ∃ W : Nat,
      (0 ≤ (s : Int) * S1_t * W - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) ∧
      (0 ≤ (2 * (s : Int)) * s * (4 * dm * (t * sMB) - 4 * b2 * (2 * s)) * W -
        4 * v * (6 * (t * sMB) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) - 2 * (2 * (s : Int)) * sMB * (4 * dm * (t * sMB) - 4 * b2 * (2 * s)))) ∧
      (0 ≤ 48 * (s : Int) * Mt1 * bq_t - UB * v * (W + 8 * dt3) * D1_t) ∧
      (0 ≤ 48 * (s : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s)) -
        UB * v * (W + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s))) ∧
      (0 ≤ 48 * (Mt1 : Int) * ba_t - UB * v * (W + 8 * dt3) * D1_t) ∧
      (0 ≤ 48 * (Mt1 : Int) * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) -
        UB * v * (W + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s))) := by
    let D1_lo : Int := 4 * b2 * (t * sMB) - 4 * b2 * (2 * s)
    let S1_lo : Int := 4 * dm * (t * sMB) - 4 * b2 * (2 * s)
    let bq_lo : Int := ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s)
    let ba_lo : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)
    by_cases hC1 : u ≤ x0
    · let _a := x0 - u
      let _b := u
      let WR := 6 * v + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 0
      let WRdt := WR + 8 * dt3
      obtain ⟨h_rx0_B0_C1, h_ru_B0_C1⟩ := reparam_C1 x0 u _a _b hC1 rfl rfl
      have h_WR_x0_B0_C1 : 6 * x0 + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 12 = WR := mk_WR_x0 6 5 2 16 1 0 x0 u dt e3 zp v WR hv_eq rfl
      have h_WRdt_x0_B0_C1 : 6 * x0 + 5 * u + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := mk_WRdt_x0 6 5 2 16 1 12 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B0_C1 rfl hdt3_eq
      have h_B0_C1_Mt1 : 19 * _a + 31 * _b + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 19 31 86 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_Mt1
      have h_B0_C1_UB : 1 * _a + 2 * _b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB := subcone_lin_5 1 1 0 0 0 3 1 2 3 1 1 0 1 0 x0 u _a _b dt e3 zp (UB) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_UB
      have h_B0_C1_WR : 6 * _a + 11 * _b + 2 * dt + 16 * e3 + 1 * zp + 12 = WR := subcone_lin_5 6 5 2 16 1 12 6 11 12 1 1 0 1 0 x0 u _a _b dt e3 zp (WR) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_WR_x0_B0_C1
      have h_B0_C1_WRdt : 6 * _a + 11 * _b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := subcone_lin_5 6 5 18 16 1 36 6 11 36 1 1 0 1 0 x0 u _a _b dt e3 zp (WRdt) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_WRdt_x0_B0_C1
      have h_B0_C1_b2 : 43 * _a + 63 * _b + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * b2 := subcone_lin_5 43 20 86 43 5 149 43 63 149 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_b2
      have h_B0_C1_dm : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 43 46 132 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_dm
      have h_B0_C1_s : 36 * _a + 48 * _b + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s := subcone_lin_5 36 12 55 19 3 120 36 48 120 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * s) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_s
      have h_B0_C1_sMB : 55 * _a + 79 * _b + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 55 79 206 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_sMB
      have h_B0_C1_t : 24 * _a + 32 * _b + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t := subcone_lin_5 24 8 31 24 2 80 24 32 80 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * t) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_t
      have h_B0_C1_tmS : 24 * _a + 32 * _b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS17 := subcone_lin_5 24 8 31 24 2 63 24 32 63 1 1 0 1 0 x0 u _a _b dt e3 zp (tmS17) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_tmS
      have h_B0_C1_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 0 1 0 x0 u _a _b dt e3 zp (v) h_rx0_B0_C1 h_ru_B0_C1 (by decide) (by decide) (by decide) h_B0_vB
      refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hc := cert_B0_C1_gt _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B0_C1_WR h_B0_C1_b2 h_B0_C1_dm h_B0_C1_s h_B0_C1_sMB h_B0_C1_t h_B0_C1_tmS h_B0_C1_vB
        rw [← htmS17] at hc
        have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
          dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
        exact int_unscale 4913 (by decide) 0 _ h1
      · have hc := cert_B0_C1_glo _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C1_WR h_B0_C1_b2 h_B0_C1_dm h_B0_C1_s h_B0_C1_sMB h_B0_C1_t h_B0_C1_vB
        have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
            4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
          dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
        exact int_unscale 1419857 (by decide) 0 _ h1
      · have hc := cert_B0_C1_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C1_Mt1 h_B0_C1_UB h_B0_C1_WRdt h_B0_C1_b2 h_B0_C1_dm h_B0_C1_s h_B0_C1_t h_B0_C1_tmS h_B0_C1_vB
        rw [← htmS17] at hc
        have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
          dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
        exact int_unscale 1419857 (by decide) 0 _ h1
      · have hc := cert_B0_C1_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C1_Mt1 h_B0_C1_UB h_B0_C1_WRdt h_B0_C1_b2 h_B0_C1_dm h_B0_C1_s h_B0_C1_sMB h_B0_C1_t h_B0_C1_vB
        have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
          dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
        exact int_unscale 24137569 (by decide) 0 _ h1
      · have hc := cert_B0_C1_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C1_Mt1 h_B0_C1_UB h_B0_C1_WRdt h_B0_C1_b2 h_B0_C1_dm h_B0_C1_s h_B0_C1_t h_B0_C1_tmS h_B0_C1_vB
        rw [← htmS17] at hc
        have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
          dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
        exact int_unscale 1419857 (by decide) 0 _ h1
      · exact case3_43_4_regimeB_eps0_C1_halo k x0 u dt e3 zp t s dm Mt1 sMB UB v dt3 b2 _a _b WR WRdt
          h17k hC1 hv_eq rfl rfl rfl rfl hdt3_eq
          h_B0_t h_B0_s h_B0_dm h_B0_Mt1 h_B0_sMB h_B0_vB h_B0_UB h_B0_b2
    · by_cases hC2 : u ≤ 2 * x0 + 1
      · let _a := 2 * x0 + 1 - u
        let _b := u - x0 - 1
        let WR := 6 * v + 6 * u + 2 * dt + 16 * e3 + 1 * zp + 12
        let WRdt := WR + 8 * dt3
        obtain ⟨h_rx0_B0_C2, h_ru_B0_C2⟩ := reparam_C2 x0 u _a _b hC1 hC2 rfl rfl
        have h_WR_x0_B0_C2 : 6 * x0 + 6 * u + 2 * dt + 16 * e3 + 1 * zp + 24 = WR := mk_WR_x0 6 6 2 16 1 12 x0 u dt e3 zp v WR hv_eq rfl
        have h_WRdt_x0_B0_C2 : 6 * x0 + 6 * u + 18 * dt + 16 * e3 + 1 * zp + 48 = WRdt := mk_WRdt_x0 6 6 2 16 1 24 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B0_C2 rfl hdt3_eq
        have h_B0_C2_Mt1 : 31 * _a + 43 * _b + 55 * dt + 19 * e3 + 3 * zp + 98 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 31 43 98 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_Mt1
        have h_B0_C2_UB : 2 * _a + 3 * _b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB := subcone_lin_5 1 1 0 0 0 3 2 3 4 1 1 1 2 1 x0 u _a _b dt e3 zp (UB) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_UB
        have h_B0_C2_WR : 12 * _a + 18 * _b + 2 * dt + 16 * e3 + 1 * zp + 30 = WR := subcone_lin_5 6 6 2 16 1 24 12 18 30 1 1 1 2 1 x0 u _a _b dt e3 zp (WR) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_WR_x0_B0_C2
        have h_B0_C2_WRdt : 12 * _a + 18 * _b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt := subcone_lin_5 6 6 18 16 1 48 12 18 54 1 1 1 2 1 x0 u _a _b dt e3 zp (WRdt) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_WRdt_x0_B0_C2
        have h_B0_C2_b2 : 63 * _a + 83 * _b + 86 * dt + 43 * e3 + 5 * zp + 169 = 17 * b2 := subcone_lin_5 43 20 86 43 5 149 63 83 169 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_b2
        have h_B0_C2_dm : 46 * _a + 49 * _b + 86 * dt + 43 * e3 + 5 * zp + 135 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 46 49 135 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_dm
        have h_B0_C2_s : 48 * _a + 60 * _b + 55 * dt + 19 * e3 + 3 * zp + 132 = 17 * s := subcone_lin_5 36 12 55 19 3 120 48 60 132 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * s) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_s
        have h_B0_C2_sMB : 79 * _a + 103 * _b + 110 * dt + 38 * e3 + 6 * zp + 230 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 79 103 230 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_sMB
        have h_B0_C2_t : 32 * _a + 40 * _b + 31 * dt + 24 * e3 + 2 * zp + 88 = 17 * t := subcone_lin_5 24 8 31 24 2 80 32 40 88 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * t) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_t
        have h_B0_C2_tmS : 32 * _a + 40 * _b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS17 := subcone_lin_5 24 8 31 24 2 63 32 40 71 1 1 1 2 1 x0 u _a _b dt e3 zp (tmS17) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_tmS
        have h_B0_C2_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 1 2 1 x0 u _a _b dt e3 zp (v) h_rx0_B0_C2 h_ru_B0_C2 (by decide) (by decide) (by decide) h_B0_vB
        refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hc := cert_B0_C2_gt _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B0_C2_WR h_B0_C2_b2 h_B0_C2_dm h_B0_C2_s h_B0_C2_sMB h_B0_C2_t h_B0_C2_tmS h_B0_C2_vB
          rw [← htmS17] at hc
          have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
            dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
          exact int_unscale 4913 (by decide) 0 _ h1
        · have hc := cert_B0_C2_glo _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C2_WR h_B0_C2_b2 h_B0_C2_dm h_B0_C2_s h_B0_C2_sMB h_B0_C2_t h_B0_C2_vB
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
              4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
            dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
          exact int_unscale 1419857 (by decide) 0 _ h1
        · have hc := cert_B0_C2_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C2_Mt1 h_B0_C2_UB h_B0_C2_WRdt h_B0_C2_b2 h_B0_C2_dm h_B0_C2_s h_B0_C2_t h_B0_C2_tmS h_B0_C2_vB
          rw [← htmS17] at hc
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
            dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
          exact int_unscale 1419857 (by decide) 0 _ h1
        · have hc := cert_B0_C2_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C2_Mt1 h_B0_C2_UB h_B0_C2_WRdt h_B0_C2_b2 h_B0_C2_dm h_B0_C2_s h_B0_C2_sMB h_B0_C2_t h_B0_C2_vB
          have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
            dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
          exact int_unscale 24137569 (by decide) 0 _ h1
        · have hc := cert_B0_C2_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C2_Mt1 h_B0_C2_UB h_B0_C2_WRdt h_B0_C2_b2 h_B0_C2_dm h_B0_C2_s h_B0_C2_t h_B0_C2_tmS h_B0_C2_vB
          rw [← htmS17] at hc
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
            dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
          exact int_unscale 1419857 (by decide) 0 _ h1
        · have hc_halo := cert_B0_C2_halo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C2_Mt1 h_B0_C2_UB h_B0_C2_WRdt h_B0_C2_b2 h_B0_C2_dm h_B0_C2_s h_B0_C2_sMB h_B0_C2_t h_B0_C2_vB
          have h1_halo : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
            dsimp only [ba_lo, D1_lo]; dsimp only [WRdt] at hc_halo; simp only [natCast_add_eq, natCast_mul_eq] at hc_halo ⊢; grind
          exact int_unscale 24137569 (by decide) 0 _ h1_halo
      · by_cases hC3a : u ≤ 3 * x0 + 2
        · let _a := 3 * x0 + 2 - u
          let _b := u - 2 * x0 - 2
          let WR := 11 * v + 4 * u + 2 * dt + 16 * e3 + 1 * zp + 20
          let WRdt := WR + 8 * dt3
          obtain ⟨h_rx0_B0_C3a, h_ru_B0_C3a⟩ := reparam_C3a x0 u _a _b hC2 hC3a rfl rfl
          have h_WR_x0_B0_C3a : 11 * x0 + 4 * u + 2 * dt + 16 * e3 + 1 * zp + 42 = WR := mk_WR_x0 11 4 2 16 1 20 x0 u dt e3 zp v WR hv_eq rfl
          have h_WRdt_x0_B0_C3a : 11 * x0 + 4 * u + 18 * dt + 16 * e3 + 1 * zp + 66 = WRdt := mk_WRdt_x0 11 4 2 16 1 42 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B0_C3a rfl hdt3_eq
          have h_B0_C3a_Mt1 : 43 * _a + 55 * _b + 55 * dt + 19 * e3 + 3 * zp + 110 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 43 55 110 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_Mt1
          have h_B0_C3a_UB : 3 * _a + 4 * _b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB := subcone_lin_5 1 1 0 0 0 3 3 4 5 1 1 2 3 2 x0 u _a _b dt e3 zp (UB) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_UB
          have h_B0_C3a_WR : 19 * _a + 23 * _b + 2 * dt + 16 * e3 + 1 * zp + 50 = WR := subcone_lin_5 11 4 2 16 1 42 19 23 50 1 1 2 3 2 x0 u _a _b dt e3 zp (WR) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_WR_x0_B0_C3a
          have h_B0_C3a_WRdt : 19 * _a + 23 * _b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt := subcone_lin_5 11 4 18 16 1 66 19 23 74 1 1 2 3 2 x0 u _a _b dt e3 zp (WRdt) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_WRdt_x0_B0_C3a
          have h_B0_C3a_b2 : 83 * _a + 103 * _b + 86 * dt + 43 * e3 + 5 * zp + 189 = 17 * b2 := subcone_lin_5 43 20 86 43 5 149 83 103 189 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_b2
          have h_B0_C3a_dm : 49 * _a + 52 * _b + 86 * dt + 43 * e3 + 5 * zp + 138 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 49 52 138 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_dm
          have h_B0_C3a_s : 60 * _a + 72 * _b + 55 * dt + 19 * e3 + 3 * zp + 144 = 17 * s := subcone_lin_5 36 12 55 19 3 120 60 72 144 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * s) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_s
          have h_B0_C3a_sMB : 103 * _a + 127 * _b + 110 * dt + 38 * e3 + 6 * zp + 254 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 103 127 254 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_sMB
          have h_B0_C3a_t : 40 * _a + 48 * _b + 31 * dt + 24 * e3 + 2 * zp + 96 = 17 * t := subcone_lin_5 24 8 31 24 2 80 40 48 96 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * t) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_t
          have h_B0_C3a_tmS : 40 * _a + 48 * _b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS17 := subcone_lin_5 24 8 31 24 2 63 40 48 79 1 1 2 3 2 x0 u _a _b dt e3 zp (tmS17) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_tmS
          have h_B0_C3a_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 2 3 2 x0 u _a _b dt e3 zp (v) h_rx0_B0_C3a h_ru_B0_C3a (by decide) (by decide) (by decide) h_B0_vB
          refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hc := cert_B0_C3a_gt _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B0_C3a_WR h_B0_C3a_b2 h_B0_C3a_dm h_B0_C3a_s h_B0_C3a_sMB h_B0_C3a_t h_B0_C3a_tmS h_B0_C3a_vB
            rw [← htmS17] at hc
            have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
              dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 4913 (by decide) 0 _ h1
          · have hc := cert_B0_C3a_glo _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C3a_WR h_B0_C3a_b2 h_B0_C3a_dm h_B0_C3a_s h_B0_C3a_sMB h_B0_C3a_t h_B0_C3a_vB
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
                4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
              dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B0_C3a_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C3a_Mt1 h_B0_C3a_UB h_B0_C3a_WRdt h_B0_C3a_b2 h_B0_C3a_dm h_B0_C3a_s h_B0_C3a_t h_B0_C3a_tmS h_B0_C3a_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B0_C3a_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C3a_Mt1 h_B0_C3a_UB h_B0_C3a_WRdt h_B0_C3a_b2 h_B0_C3a_dm h_B0_C3a_s h_B0_C3a_sMB h_B0_C3a_t h_B0_C3a_vB
            have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1
          · have hc := cert_B0_C3a_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C3a_Mt1 h_B0_C3a_UB h_B0_C3a_WRdt h_B0_C3a_b2 h_B0_C3a_dm h_B0_C3a_s h_B0_C3a_t h_B0_C3a_tmS h_B0_C3a_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc_halo := cert_B0_C3a_halo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C3a_Mt1 h_B0_C3a_UB h_B0_C3a_WRdt h_B0_C3a_b2 h_B0_C3a_dm h_B0_C3a_s h_B0_C3a_sMB h_B0_C3a_t h_B0_C3a_vB
            have h1_halo : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [ba_lo, D1_lo]; dsimp only [WRdt] at hc_halo; simp only [natCast_add_eq, natCast_mul_eq] at hc_halo ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1_halo
        · let _a := x0
          let _b := u - 3 * x0 - 3
          let WR := 14 * v + 3 * u + 2 * dt + 16 * e3 + 1 * zp + 40
          let WRdt := WR + 8 * dt3
          obtain ⟨h_rx0_B0_C3b, h_ru_B0_C3b⟩ := reparam_C3b x0 u _a _b hC3a rfl rfl
          have h_WR_x0_B0_C3b : 14 * x0 + 3 * u + 2 * dt + 16 * e3 + 1 * zp + 68 = WR := mk_WR_x0 14 3 2 16 1 40 x0 u dt e3 zp v WR hv_eq rfl
          have h_WRdt_x0_B0_C3b : 14 * x0 + 3 * u + 18 * dt + 16 * e3 + 1 * zp + 92 = WRdt := mk_WRdt_x0 14 3 2 16 1 68 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B0_C3b rfl hdt3_eq
          have h_B0_C3b_Mt1 : 55 * _a + 12 * _b + 55 * dt + 19 * e3 + 3 * zp + 122 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 55 12 122 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_Mt1
          have h_B0_C3b_UB : 4 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB := subcone_lin_5 1 1 0 0 0 3 4 1 6 1 0 3 1 3 x0 u _a _b dt e3 zp (UB) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_UB
          have h_B0_C3b_WR : 23 * _a + 3 * _b + 2 * dt + 16 * e3 + 1 * zp + 77 = WR := subcone_lin_5 14 3 2 16 1 68 23 3 77 1 0 3 1 3 x0 u _a _b dt e3 zp (WR) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_WR_x0_B0_C3b
          have h_B0_C3b_WRdt : 23 * _a + 3 * _b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt := subcone_lin_5 14 3 18 16 1 92 23 3 101 1 0 3 1 3 x0 u _a _b dt e3 zp (WRdt) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_WRdt_x0_B0_C3b
          have h_B0_C3b_b2 : 103 * _a + 20 * _b + 86 * dt + 43 * e3 + 5 * zp + 209 = 17 * b2 := subcone_lin_5 43 20 86 43 5 149 103 20 209 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_b2
          have h_B0_C3b_dm : 52 * _a + 3 * _b + 86 * dt + 43 * e3 + 5 * zp + 141 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 52 3 141 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_dm
          have h_B0_C3b_s : 72 * _a + 12 * _b + 55 * dt + 19 * e3 + 3 * zp + 156 = 17 * s := subcone_lin_5 36 12 55 19 3 120 72 12 156 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * s) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_s
          have h_B0_C3b_sMB : 127 * _a + 24 * _b + 110 * dt + 38 * e3 + 6 * zp + 278 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 127 24 278 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_sMB
          have h_B0_C3b_t : 48 * _a + 8 * _b + 31 * dt + 24 * e3 + 2 * zp + 104 = 17 * t := subcone_lin_5 24 8 31 24 2 80 48 8 104 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * t) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_t
          have h_B0_C3b_tmS : 48 * _a + 8 * _b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS17 := subcone_lin_5 24 8 31 24 2 63 48 8 87 1 0 3 1 3 x0 u _a _b dt e3 zp (tmS17) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_tmS
          have h_B0_C3b_vB : 1 * _a + 0 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 0 2 1 0 3 1 3 x0 u _a _b dt e3 zp (v) h_rx0_B0_C3b h_ru_B0_C3b (by decide) (by decide) (by decide) h_B0_vB
          refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hc := cert_B0_C3b_gt _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B0_C3b_WR h_B0_C3b_b2 h_B0_C3b_dm h_B0_C3b_s h_B0_C3b_sMB h_B0_C3b_t h_B0_C3b_tmS h_B0_C3b_vB
            rw [← htmS17] at hc
            have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
              dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 4913 (by decide) 0 _ h1
          · have hc := cert_B0_C3b_glo _a _b dt e3 zp WR (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C3b_WR h_B0_C3b_b2 h_B0_C3b_dm h_B0_C3b_s h_B0_C3b_sMB h_B0_C3b_t h_B0_C3b_vB
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
                4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
              dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B0_C3b_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C3b_Mt1 h_B0_C3b_UB h_B0_C3b_WRdt h_B0_C3b_b2 h_B0_C3b_dm h_B0_C3b_s h_B0_C3b_t h_B0_C3b_tmS h_B0_C3b_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B0_C3b_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C3b_Mt1 h_B0_C3b_UB h_B0_C3b_WRdt h_B0_C3b_b2 h_B0_C3b_dm h_B0_C3b_s h_B0_C3b_sMB h_B0_C3b_t h_B0_C3b_vB
            have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1
          · have hc := cert_B0_C3b_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_C3b_Mt1 h_B0_C3b_UB h_B0_C3b_WRdt h_B0_C3b_b2 h_B0_C3b_dm h_B0_C3b_s h_B0_C3b_t h_B0_C3b_tmS h_B0_C3b_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc_halo := cert_B0_C3b_halo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_C3b_Mt1 h_B0_C3b_UB h_B0_C3b_WRdt h_B0_C3b_b2 h_B0_C3b_dm h_B0_C3b_s h_B0_C3b_sMB h_B0_C3b_t h_B0_C3b_vB
            have h1_halo : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [ba_lo, D1_lo]; dsimp only [WRdt] at hc_halo; simp only [natCast_add_eq, natCast_mul_eq] at hc_halo ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1_halo
  rcases hsubcone with ⟨W_sub, hgt_s, hglo_s, hhqt_s, hhqlo_s, hhat_s, hhalo_s⟩
  have hs_nn : (0 : Int) ≤ s := Int.natCast_nonneg s
  have hs_pos_nat : 0 < s := by rw [hs_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hhat_mul : 0 ≤ 48 * (s : Int) * Mt1 * ba_t - s * UB * v * (W_sub + 8 * dt3) * D1_t := by
    have := Int.mul_le_mul_of_nonneg_left hhat_s hs_nn; grind
  have hhalo_mul : 0 ≤ 48 * (s : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) -
      s * UB * v * (W_sub + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) := by
    have := Int.mul_le_mul_of_nonneg_left hhalo_s hs_nn; grind
  obtain ⟨hwj, hSp, hDS, hmx, hif⟩ := case3_43_4_regimeB_eps0_from_ep
    t s w dm dt j r' s' α b2 v Mt1 UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap
    hj2 hjt hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hb2_pos hdm_pos hMt1_pos hdt_lt hU_ub
    hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt
    (t * sMB) (2 * s) (Nat.mul_pos (by decide) hs_pos_nat) (by rw [Nat.mul_comm j (2 * s)]; exact hjlo) s sMB hs_pos_nat hsMB_2s' hαs_le W_sub
    hD1_lo hS1_lo hwj_lo hbq_lo hba_lo htail_lo hgt_s hglo_s hhqt_s hhqlo_s hhat_mul hhalo_mul
  exact ⟨hD_pos, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmx, hwj, hSp, hDS, hmx, hif⟩

theorem case3_43_4_regimeB_eps0_BrL
    (dt e3 t s w dm j r' s' α b2 x0 u v zp Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hU_ub : U_gap = UB)
    (h_B0_t : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t)
    (h_B0_s : 36 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s)
    (h_B0_dm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm)
    (h_B0_w : 86 * x0 + 23 * u + 172 * dt + 86 * e3 + 10 * zp + 281 = 17 * w)
    (h_B0_Mt1 : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1)
    (h_B0_Y : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 103 = 17 * Y)
    (h_B0_sMB : 55 * x0 + 24 * u + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB)
    (h_B0_vB : 1 * x0 + 0 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (h_B0_UB : 1 * x0 + 1 * u + 0 * dt + 0 * e3 + 0 * zp + 3 = UB)
    (h_B0_tmS : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS17)
    (h_B0_WL : 5 * x0 + 3 * u + 2 * dt + 10 * e3 + 1 * zp + 10 = WL)
    (h_B0_WLdt : 5 * x0 + 3 * u + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt)
    (h_B0_linL : 30 * x0 + 56 * u + 200 * dt + 100 * e3 + 10 * zp + 160 = linL)
    (h_B0_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * b2)
    (hts' : t * s' ≤ s * j) (hj2 : 2 ≤ j) (hjt : j ≤ t) (ht2 : 2 ≤ t)
    (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'pos : 0 < s') (hUB_pos : 0 < UB)
    (hs_add : s = Mt1 + v) (hs'_add : s' = Mt1 + α) (hsMB_eq : sMB = s + Mt1) (hY_eq : Y = Mt1 + 1)
    (hb2_pos : 1 ≤ b2) (hdm_pos : 1 ≤ dm) (hMt1_pos : 1 ≤ Mt1) (hdt_lt : 2 * dt < dt3)
    (htmS17 : 17 * (t - 1) = tmS17) (hWLdt_eq : WLdt = WL + 8 * dt3)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dm + dm * dm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm) (hα_eq : α + 1 = r')
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hD_pos : 0 < D)
    (hD1t_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2)
    (hS1t_pos : (1 : Int) ≤ 4 * dm * t - 4 * b2)
    (hbqt_pos : (1 : Int) ≤ ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v))
    (hbat_pos : (1 : Int) ≤ ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm))
    (htailt : 0 ≤ (s : Int) * (4 * dm * t - 4 * b2) - (4 * b2 * t - 4 * b2) * v)
    (hBrL : ¬(v ≤ 2 * α)) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have h2α_le : 2 * α ≤ v := Nat.le_of_lt (Nat.lt_of_not_ge hBrL)
  have hY_le_s' : Y ≤ s' := by rw [hY_eq, hs'_add]; exact Nat.add_le_add_left hα_pos Mt1
  have hjlo : t * Y ≤ s * j := Nat.le_trans (Nat.mul_le_mul_left t hY_le_s') hts'
  have hαsMB_le : α * sMB ≤ v * s' := by
    have hs'_c : (s' : Int) = Mt1 + α := by rw [hs'_add]; simp only [natCast_add_eq]
    have hs_c : (s : Int) = Mt1 + v := by rw [hs_add]; simp only [natCast_add_eq]
    have hsMB_c : (sMB : Int) = s + Mt1 := by rw [hsMB_eq]; simp only [natCast_add_eq]
    have hid : (v : Int) * s' - α * sMB = Mt1 * (v - 2 * α) := by grind
    have hnn : (0 : Int) ≤ Mt1 * ((v : Int) - 2 * α) := Int.mul_nonneg (Int.natCast_nonneg Mt1) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr h2α_le))
    omega
  have h2Mt1_2s' : 2 * Mt1 ≤ 2 * s' := by
    rw [hs'_add]; exact Nat.mul_le_mul_left 2 (Nat.le_add_right Mt1 α)
  have hD1_lo : (1 : Int) ≤ 4 * b2 * (t * Y) - 4 * b2 * s := by
    have hc := cert_B0_BrL_D1 x0 u dt e3 zp (17 * Y) (17 * b2) (17 * s) (17 * t) h_B0_Y h_B0_b2 h_B0_s h_B0_t
    have h1 : (0 : Int) < 4913 * (4 * (b2 : Int) * (t * Y) - 4 * b2 * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hS1_lo : (1 : Int) ≤ 4 * dm * (t * Y) - 4 * b2 * s := by
    have hc := cert_B0_BrL_S1 x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dm) (17 * s) (17 * t) h_B0_Y h_B0_b2 h_B0_dm h_B0_s h_B0_t
    have h1 : (0 : Int) < 4913 * (4 * (dm : Int) * (t * Y) - 4 * b2 * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hwj_lo : (w : Int) * s ≤ (t * Y) * dm := by
    have hc := cert_B0_BrL_wj x0 u dt e3 zp (17 * Y) (17 * dm) (17 * s) (17 * t) (17 * w) h_B0_Y h_B0_dm h_B0_s h_B0_t h_B0_w
    have h1 : (4913 : Int) * ((w : Int) * s) ≤ 4913 * ((t * Y : Int) * dm) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 4913 (by decide) _ _ h1
  have hbq_lo : (1 : Int) ≤ ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s := by
    have hc := cert_B0_BrL_bqlo x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dm) (17 * s) (17 * t) v h_B0_Y h_B0_b2 h_B0_dm h_B0_s h_B0_t h_B0_vB
    have h1 : (0 : Int) < 83521 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have hba_lo : (1 : Int) ≤ ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s := by
    have hc := cert_B0_BrL_balo x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dm) (17 * s) (17 * t) v h_B0_Y h_B0_b2 h_B0_dm h_B0_s h_B0_t h_B0_vB
    have h1 : (0 : Int) < 1419857 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 1419857 (by decide) 0 _ h1
  have htail_lo : 0 ≤ (s : Int) * (4 * dm * (t * Y) - 4 * b2 * s) - (4 * b2 * (t * Y) - 4 * b2 * s) * v := by
    have hc := cert_B0_BrL_taillo x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dm) (17 * s) (17 * t) v h_B0_Y h_B0_b2 h_B0_dm h_B0_s h_B0_t h_B0_vB
    have h1 : (83521 : Int) * 0 ≤ 83521 * ((s : Int) * (4 * dm * (t * Y) - 4 * b2 * s) - (4 * b2 * (t * Y) - 4 * b2 * s) * v) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 83521 (by decide) 0 _ h1
  have hgt : 0 ≤ (sMB : Int) * S1_t * WL - 4 * v * (6 * t * D1_t - 2 * (2 * Mt1) * S1_t) := by
    have hc := cert_B0_BrL_gt x0 u dt e3 zp (17 * Mt1) WL (17 * b2) (17 * dm) (17 * sMB) (17 * t) tmS17 v h_B0_Mt1 h_B0_WL h_B0_b2 h_B0_dm h_B0_sMB h_B0_t h_B0_tmS h_B0_vB
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((sMB : Int) * S1_t * WL - 4 * v * (6 * t * D1_t - 2 * (2 * Mt1) * S1_t)) := by
      dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 4913 (by decide) 0 _ h1
  have hglo : 0 ≤ (s : Int) * sMB * (4 * dm * (t * Y) - 4 * b2 * s) * WL -
      4 * v * (6 * (t * Y) * (4 * b2 * (t * Y) - 4 * b2 * s) - 2 * s * (2 * Mt1) * (4 * dm * (t * Y) - 4 * b2 * s)) := by
    have hc := cert_B0_BrL_glo x0 u dt e3 zp (17 * Mt1) WL (17 * Y) (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_Mt1 h_B0_WL h_B0_Y h_B0_b2 h_B0_dm h_B0_s h_B0_sMB h_B0_t h_B0_vB
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((s : Int) * sMB * (4 * dm * (t * Y) - 4 * b2 * s) * WL -
        4 * v * (6 * (t * Y) * (4 * b2 * (t * Y) - 4 * b2 * s) - 2 * s * (2 * Mt1) * (4 * dm * (t * Y) - 4 * b2 * s))) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqt : 0 ≤ 48 * (sMB : Int) * Mt1 * bq_t - UB * v * (WL + 8 * dt3) * D1_t := by
    have hc := cert_B0_BrL_hqt x0 u dt e3 zp (17 * Mt1) UB WLdt (17 * b2) (17 * dm) (17 * sMB) (17 * t) tmS17 v h_B0_Mt1 h_B0_UB h_B0_WLdt h_B0_b2 h_B0_dm h_B0_sMB h_B0_t h_B0_tmS h_B0_vB
    rw [← htmS17, hWLdt_eq] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (sMB : Int) * Mt1 * bq_t - UB * v * (WL + 8 * dt3) * D1_t) := by
      dsimp only [bq_t, D1_t]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqlo : 0 ≤ 48 * (sMB : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s) -
      UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s) := by
    have hc := cert_B0_BrL_hqlo x0 u dt e3 zp (17 * Mt1) UB WLdt (17 * Y) (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) v h_B0_Mt1 h_B0_UB h_B0_WLdt h_B0_Y h_B0_b2 h_B0_dm h_B0_s h_B0_sMB h_B0_t h_B0_vB
    rw [hWLdt_eq] at hc
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (sMB : Int) * Mt1 * (((b2 : Int) * dm + dm * dm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s) -
        UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  have hhat : 0 ≤ 48 * (sMB : Int) * Mt1 * ba_t - s * UB * v * (WL + 8 * dt3) * D1_t := by
    have hc := cert_B0_BrL_hat x0 u dt e3 zp (17 * Mt1) UB WLdt (17 * b2) (17 * dm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B0_Mt1 h_B0_UB h_B0_WLdt h_B0_b2 h_B0_dm h_B0_s h_B0_sMB h_B0_t h_B0_tmS h_B0_vB
    rw [← htmS17, hWLdt_eq] at hc
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (sMB : Int) * Mt1 * ba_t - s * UB * v * (WL + 8 * dt3) * D1_t) := by
      dsimp only [ba_t, D1_t]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  have hhalo : 0 ≤ 48 * (sMB : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s) -
      s * UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s) := by
    have hc_b2 := cert_B0_BrL_b2b x0 u dt e3 zp UB WLdt linL (17 * sMB) h_B0_UB h_B0_WLdt h_B0_linL h_B0_sMB
    have hc_b1 := cert_B0_BrL_b1alo x0 u dt e3 zp (17 * Mt1) (17 * Y) (17 * b2) (17 * dm) linL (17 * s) (17 * t) v h_B0_Mt1 h_B0_Y h_B0_b2 h_B0_dm h_B0_linL h_B0_s h_B0_t h_B0_vB
    have h_b2 : 17 * (UB : Int) * (WL + 8 * dt3) ≤ (sMB : Int) * linL := by
      rw [hWLdt_eq] at hc_b2
      have h1 : (17 : Int) * (17 * (UB : Int) * (WL + 8 * dt3)) ≤ 17 * ((sMB : Int) * linL) := by
        simp only [natCast_add_eq, natCast_mul_eq] at hc_b2 ⊢; grind
      exact int_unscale 17 (by decide) _ _ h1
    have h_b1 : (4 * b2 * (t * Y) - 4 * b2 * s : Int) * (s : Int) * v * linL ≤
        17 * (48 * (Mt1 : Int) * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s)) := by
      have h1 : (1419857 : Int) * ((4 * b2 * (t * Y) - 4 * b2 * s : Int) * s * v * linL) ≤
          1419857 * (17 * (48 * (Mt1 : Int) * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s))) := by
        simp only [natCast_mul_eq] at hc_b1 ⊢; grind
      exact int_unscale 1419857 (by decide) _ _ h1
    have hmul_sMB := Int.mul_le_mul_of_nonneg_left h_b1 (Int.natCast_nonneg sMB)
    have hcoef : (0 : Int) ≤ (4 * b2 * (t * Y) - 4 * b2 * s) * s * v :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_trans (by decide) hD1_lo) (Int.natCast_nonneg s)) (Int.natCast_nonneg v)
    have hmul_rest := Int.mul_le_mul_of_nonneg_left h_b2 hcoef
    have hcomb : (17 : Int) * ((s : Int) * UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s)) ≤
        17 * (48 * (sMB : Int) * Mt1 * (((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s)) := by
      have := hmul_rest; have := hmul_sMB; grind
    exact Int.sub_nonneg.mpr (int_unscale 17 (by decide) _ _ hcomb)
  have hs_pos : 0 < s := by rw [hs_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hsMB_pos : 0 < sMB := by rw [hsMB_eq]; exact Nat.add_pos_right s hMt1_pos
  have ⟨hwj, hSp, hDS, hmx, hif⟩ := case3_43_4_regimeB_eps0_from_ep
    t s w dm dt j r' s' α b2 v Mt1 UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap
    hj2 hjt hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hb2_pos hdm_pos hMt1_pos hdt_lt hU_ub
    hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt
    (t * Y) s hs_pos (by rw [Nat.mul_comm j s]; exact hjlo) sMB (2 * Mt1) hsMB_pos h2Mt1_2s' hαsMB_le WL
    hD1_lo hS1_lo hwj_lo hbq_lo hba_lo htail_lo hgt hglo hhqt hhqlo hhat hhalo
  exact ⟨hD_pos, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmx, hwj, hSp, hDS, hmx, hif⟩

theorem case3_43_4_regimeB_eps0_core
    (k p dt e3 t s ℓ M w dm r st j r' s' α b2 x0 u v zp Mt Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (_h3M : ¬(3 * M ≤ p))
    (hr : r = ℓ - M) (_hMℓ : M < ℓ) (_hst : st < r) (hts' : t * s' ≤ s * j)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) (_hr3 : 3 ≤ r) (hr'2 : 2 ≤ r')
    (hdm_pos : 1 ≤ dm) (_htM : t < M) (_hrs : r < s)
    (hr'_eq : r' + st = r) (hs'_eq : s' + st = s) (hα_eq : α + 1 = r')
    (hx0_eq : x0 + 3 = r) (hu_eq : p + 1 + u = 3 * M) (hv_eq : v = x0 + 2)
    (hzp : 4 * p = 43 * k + zp)
    (hb2_eq : b2 + 0 = M)
    (hMt_eq : t + Mt = M) (hMt1_eq : Mt1 = Mt + 1) (hY_eq : Y = Mt1 + 1)
    (hsMB_eq : sMB = s + Mt1) (hUB_eq : UB = x0 + u + 3) (hdt3_eq : dt3 = 2 * dt + 3)
    (hWL_eq : WL = 5 * v + 3 * u + 2 * dt + 10 * e3 + zp) (hWLdt_eq : WLdt = WL + 8 * dt3)
    (hlinL_eq : linL = 100 + 30 * v + 56 * u + 200 * dt + 100 * e3 + 10 * zp)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dm + dm * dm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hU_eq : U_gap = ℓ - 1 - dm) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  obtain ⟨h17k, h_B0_t, h_B0_s, h_B0_dm, h_B0_w, h_B0_Mt1, h_B0_Y, h_B0_sMB,
      h_B0_tmS, h_B0_M⟩ :=
    case3_43_4_regimeB_r3_lin1 k p dt e3 t s ℓ M w dm r x0 u zp Mt Mt1 Y sMB tmS17
      hp ht hs hℓ hw hdm hr hx0_eq hu_eq hzp hMt_eq hMt1_eq hY_eq hsMB_eq htmS17 ht2
  obtain ⟨hU_ub, h_B0_vB, h_B0_UB, h_B0_dt3, h_B0_WL, h_B0_WLdt, h_B0_linL⟩ :=
    case3_43_4_regimeB_r3_lin2 p x0 u dt e3 zp v UB dt3 WL WLdt linL ℓ M dm U_gap
      hdm hdm_pos hU_eq (by rw [← hr]; exact hx0_eq) hu_eq hv_eq hUB_eq hdt3_eq hWL_eq hWLdt_eq hlinL_eq h2M (by rw [← hr]; exact _hr3)
  have hα_pos : 1 ≤ α := by rw [← hα_eq] at hr'2; exact Nat.le_of_add_le_add_right (show 1 + 1 ≤ α + 1 from hr'2)
  have hα_le_v : α ≤ v := by
    have : r' ≤ r := by rw [← hr'_eq]; exact Nat.le_add_right r' st
    clear h17k h_B0_t h_B0_s h_B0_dm h_B0_w h_B0_Mt1 h_B0_Y h_B0_sMB h_B0_tmS h_B0_M h_B0_vB h_B0_UB h_B0_dt3 h_B0_WL h_B0_WLdt h_B0_linL
    omega
  have hs'_add : s' = Mt1 + α := by clear h17k h_B0_t h_B0_s h_B0_dm h_B0_w h_B0_Mt1 h_B0_Y h_B0_sMB h_B0_tmS h_B0_M h_B0_vB h_B0_UB h_B0_dt3 h_B0_WL h_B0_WLdt h_B0_linL; omega
  have hs_add : s = Mt1 + v := by clear h17k h_B0_t h_B0_s h_B0_dm h_B0_w h_B0_Mt1 h_B0_Y h_B0_sMB h_B0_tmS h_B0_M h_B0_vB h_B0_UB h_B0_dt3 h_B0_WL h_B0_WLdt h_B0_linL; omega
  have hs'pos : 0 < s' := by rw [hs'_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le (by decide) hα_pos)
  have hUB_pos : 0 < UB := by rw [hUB_eq]; exact Nat.add_pos_right _ (by decide)
  have hMt1_pos : 1 ≤ Mt1 := by rw [hMt1_eq]; exact Nat.le_add_left 1 Mt
  have hdt_lt : 2 * dt < dt3 := by rw [hdt3_eq]; exact Nat.lt_add_of_pos_right (by decide)
  have h_B0_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * b2 :=
    lin_b2_of_M (43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp) 149 M b2 0 h_B0_M hb2_eq (by decide)
  have hb2_pos : 1 ≤ b2 := nat_pos_of_int_lt_17 b2 (cert_B0_b2pos x0 u dt e3 zp (17 * b2) h_B0_b2)
  have hdmm_pos : 1 ≤ dm := nat_pos_of_int_lt_17 dm (cert_B0_dm_eps x0 u dt e3 zp (17 * dm) h_B0_dm)
  have hD_pos : 0 < D := by rw [hD_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb2_pos) (Nat.lt_of_lt_of_le (by decide) hj2)) (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hj2))
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dm + dm * dm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dm + dm * dm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have hD1t_pos : (1 : Int) ≤ D1_t := by
    have hc := cert_B0_D1t x0 u dt e3 zp (17 * b2) tmS17 h_B0_b2 h_B0_tmS
    rw [← htmS17] at hc
    have h1 : (0 : Int) < 289 * D1_t := by
      dsimp only [D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_lt_unscale 289 (by decide) 0 D1_t h1
  have hS1t_pos : (1 : Int) ≤ S1_t := by
    have hc := cert_B0_S1t x0 u dt e3 zp (17 * b2) (17 * dm) (17 * t) h_B0_b2 h_B0_dm h_B0_t
    have h1 : (0 : Int) < 289 * S1_t := by dsimp only [S1_t]; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 289 (by decide) 0 S1_t h1
  have hbqt_pos : (1 : Int) ≤ bq_t := by
    have hc := cert_B0_bqt x0 u dt e3 zp (17 * b2) (17 * dm) (17 * t) v h_B0_b2 h_B0_dm h_B0_t h_B0_vB
    have h1 : (0 : Int) < 4913 * bq_t := by dsimp only [bq_t]; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 bq_t h1
  have hbat_pos : (1 : Int) ≤ ba_t := by
    have hc := cert_B0_bat x0 u dt e3 zp (17 * b2) (17 * dm) (17 * s) (17 * t) v h_B0_b2 h_B0_dm h_B0_s h_B0_t h_B0_vB
    have h1 : (0 : Int) < 83521 * ba_t := by dsimp only [ba_t]; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 ba_t h1
  have htailt : 0 ≤ (s : Int) * S1_t - D1_t * v := by
    have hc := cert_B0_tailt x0 u dt e3 zp (17 * b2) (17 * dm) (17 * s) (17 * t) tmS17 v h_B0_b2 h_B0_dm h_B0_s h_B0_t h_B0_tmS h_B0_vB
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t - D1_t * v) := by
      dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 4913 (by decide) 0 _ h1
  by_cases hBrR : v ≤ 2 * α
  · exact case3_43_4_regimeB_eps0_BrR
      k dt e3 t s w dm j r' s' α b2 x0 u v zp Mt Mt1 sMB UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap tmS17
      h17k hU_ub h_B0_t h_B0_s h_B0_dm h_B0_w h_B0_Mt1 h_B0_sMB h_B0_vB h_B0_UB h_B0_dt3 h_B0_tmS h_B0_b2
      hts' hj2 hjt ht2 hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hsMB_eq hb2_pos hdm_pos hMt1_pos hdt_lt htmS17 hdt3_eq hv_eq
      hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt hBrR
  · exact case3_43_4_regimeB_eps0_BrL
      dt e3 t s w dm j r' s' α b2 x0 u v zp Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap
      hU_ub h_B0_t h_B0_s h_B0_dm h_B0_w h_B0_Mt1 h_B0_Y h_B0_sMB h_B0_vB h_B0_UB h_B0_tmS h_B0_WL h_B0_WLdt h_B0_linL h_B0_b2
      hts' hj2 hjt ht2 hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hsMB_eq hY_eq hb2_pos hdm_pos hMt1_pos hdt_lt htmS17 hWLdt_eq
      hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt hBrR

theorem case3_43_4_regimeB_eps0
    (k p dt e3 t s ℓ M w dm r st j : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : ¬(3 * M ≤ p))
    (hr : r = ℓ - M) (hMℓ : M < ℓ) (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) (hr3 : 3 ≤ r) (hr'2 : 2 ≤ r - st)
    (hdm_pos : 1 ≤ dm) (htM : t < M) (hrs : r < s) (heps_eq : dm % 2 = 0) :
    let r' := r - st
    let s' := s - st
    let m0 := (dm + 1) / 2
    let eps := 2 * m0 - dm
    let b2 := M - eps
    let D := 4 * b2 * j * (j - 1)
    let S_num := 4 * s' * (j * (dm - eps) - b2)
    let lhs0_num := s' * (j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * j * dm)
    let Q0 := s' * (r' - 1)
    let α := r' - 1
    let Qa := α * dm
    let B0_num := lhs0_num - max Q0 Qa * D
    let U_gap := ℓ - 1 - dm
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * (M - t + 1) * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * (M - t + 1) * B0_num) := by
  intro r' s' m0 eps b2 D S_num lhs0_num Q0 α Qa B0_num U_gap
  have heps_v : eps = 0 := by dsimp only [m0, eps]; omega
  let x0 := r - 3
  let u := 3 * M - p - 1
  let v := x0 + 2
  have hx0_eq : x0 + 3 = r := by dsimp only [x0]; omega
  have hu_eq : p + 1 + u = 3 * M := by dsimp only [u]; omega
  let zp := 4 * p - 43 * k
  have hzp : 4 * p = 43 * k + zp := by omega
  let Mt := M - t
  let Mt1 := M - t + 1
  let Y := Mt1 + 1
  let sMB := s + Mt1
  let UB := x0 + u + 3
  let dt3 := 2 * dt + 3
  let WL := 5 * v + 3 * u + 2 * dt + 10 * e3 + zp
  let WLdt := WL + 8 * dt3
  let linL := 100 + 30 * v + 56 * u + 200 * dt + 100 * e3 + 10 * zp
  let tmS17 := 17 * (t - 1)
  have hr'_eq : r' + st = r := by dsimp only [r']; omega
  have hs'_eq : s' + st = s := by dsimp only [s']; omega
  have hα_eq : α + 1 = r' := by dsimp only [α]; omega
  have hMt_eq : t + Mt = M := by dsimp only [Mt]; omega
  have hb2_eq : b2 + 0 = M := by dsimp only [b2]; rw [heps_v]; omega
  have hts' : t * s' ≤ s * j := by
    have h1 : s * t ≤ s * j + t * st := by
      have hsub : s * (t - j) + s * j = s * t := by rw [← Nat.mul_add, Nat.sub_add_cancel hjt]
      omega
    have h2 : t * s' + t * st = t * s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : st ≤ s)]
    have hts_c : t * s = s * t := Nat.mul_comm t s
    omega
  have hS_eq : S_num = 4 * s' * (j * dm - b2) := by dsimp only [S_num]; rw [heps_v, Nat.sub_zero]
  have hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dm + dm * dm) - 4 * b2 * j * dm) := by
    dsimp only [lhs0_num]; rw [heps_v, Nat.add_zero, Nat.sub_zero]
  exact case3_43_4_regimeB_eps0_core
    k p dt e3 t s ℓ M w dm r st j r' s' α b2 x0 u v zp Mt Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap
    hp ht ht2 hs hℓ h2M hw hdm h3M hr hMℓ hst hts' hj2 hjt hr3 hr'2 hdm_pos htM hrs
    hr'_eq hs'_eq hα_eq hx0_eq hu_eq rfl hzp hb2_eq
    hMt_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hS_eq hlhs0_eq rfl rfl rfl rfl


theorem case3_43_4_regimeB_eps1_C1_halo
    (k x0 u dt e3 zp t s dm Mt1 sMB UB v dt3 b2 dp dmm _a _b WR WRdt : Nat)
    (h17k : 17 * k = 12 * x0 + 4 * u + 24 * dt + 12 * e3 + zp + 40)
    (hC1 : u ≤ x0) (hv_eq : v = x0 + 2)
    (ha_eq : _a = x0 - u) (hb_eq : _b = u)
    (hWR_eq : WR = 6 * v + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 0)
    (hWRdt_eq : WRdt = WR + 8 * dt3) (hdt3_eq : dt3 = 2 * dt + 3)
    (h_B1_t : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t)
    (h_B1_s : 36 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s)
    (h_B1_dm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm)
    (h_B1_Mt1 : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1)
    (h_B1_sMB : 55 * x0 + 24 * u + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB)
    (h_B1_vB : 1 * x0 + 0 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (h_B1_UB : 1 * x0 + 1 * u + 0 * dt + 0 * e3 + 0 * zp + 3 = UB)
    (h_B1_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * b2)
    (h_B1_dp : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * dp)
    (h_B1_dmm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 115 = 17 * dmm)
    : 0 ≤ 48 * (Mt1 : Int) * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * sMB) -
        (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) - UB * v * (WR + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) := by
  let D1_lo : Int := 4 * b2 * (t * sMB) - 4 * b2 * (2 * s)
  let ba_lo : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)
  obtain ⟨h_rx0_c1, h_ru_c1⟩ := reparam_C1 x0 u _a _b hC1 ha_eq hb_eq
  have h_WR_x0_c1 : 6 * x0 + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 12 = WR := mk_WR_x0 6 5 2 16 1 0 x0 u dt e3 zp v WR hv_eq hWR_eq
  have h_WRdt_x0_c1 : 6 * x0 + 5 * u + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := mk_WRdt_x0 6 5 2 16 1 12 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_c1 hWRdt_eq hdt3_eq
  have h_B1_C1_Mt1 : 19 * _a + 31 * _b + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 19 31 86 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_Mt1
  have h_B1_C1_UB : 1 * _a + 2 * _b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB := subcone_lin_5 1 1 0 0 0 3 1 2 3 1 1 0 1 0 x0 u _a _b dt e3 zp (UB) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_UB
  have h_B1_C1_WRdt : 6 * _a + 11 * _b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := subcone_lin_5 6 5 18 16 1 36 6 11 36 1 1 0 1 0 x0 u _a _b dt e3 zp (WRdt) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_WRdt_x0_c1
  have h_B1_C1_b2 : 43 * _a + 63 * _b + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * b2 := subcone_lin_5 43 20 86 43 5 132 43 63 132 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * b2) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_b2
  have h_B1_C1_dm : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 43 46 132 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dm) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_dm
  have h_B1_C1_dmm : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 115 = 17 * dmm := subcone_lin_5 43 3 86 43 5 115 43 46 115 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dmm) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_dmm
  have h_B1_C1_dp : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * dp := subcone_lin_5 43 3 86 43 5 149 43 46 149 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dp) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_dp
  have h_B1_C1_s : 36 * _a + 48 * _b + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s := subcone_lin_5 36 12 55 19 3 120 36 48 120 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * s) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_s
  have h_B1_C1_sMB : 55 * _a + 79 * _b + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 55 79 206 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_sMB
  have h_B1_C1_t : 24 * _a + 32 * _b + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t := subcone_lin_5 24 8 31 24 2 80 24 32 80 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * t) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_t
  have h_B1_C1_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 0 1 0 x0 u _a _b dt e3 zp (v) h_rx0_c1 h_ru_c1 (by decide) (by decide) (by decide) h_B1_vB
  by_cases hsh0 : 1 ≤ _a
  · let _as := _a - 1
    have hs_sh0 : _a = _as + 1 := (Nat.sub_add_cancel hsh0).symm
    have hc := cert_B1_C1sh0_halo _as _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v (sh_5_0 19 31 55 19 3 86 105 _a _as 1 _b dt e3 zp (17 * Mt1) (by decide) hs_sh0 h_B1_C1_Mt1) (sh_5_0 1 2 0 0 0 3 4 _a _as 1 _b dt e3 zp UB (by decide) hs_sh0 h_B1_C1_UB) (sh_5_0 6 11 18 16 1 36 42 _a _as 1 _b dt e3 zp WRdt (by decide) hs_sh0 h_B1_C1_WRdt) (sh_5_0 43 63 86 43 5 132 175 _a _as 1 _b dt e3 zp (17 * b2) (by decide) hs_sh0 h_B1_C1_b2) (sh_5_0 43 46 86 43 5 132 175 _a _as 1 _b dt e3 zp (17 * dm) (by decide) hs_sh0 h_B1_C1_dm) (sh_5_0 43 46 86 43 5 115 158 _a _as 1 _b dt e3 zp (17 * dmm) (by decide) hs_sh0 h_B1_C1_dmm) (sh_5_0 43 46 86 43 5 149 192 _a _as 1 _b dt e3 zp (17 * dp) (by decide) hs_sh0 h_B1_C1_dp) (sh_5_0 36 48 55 19 3 120 156 _a _as 1 _b dt e3 zp (17 * s) (by decide) hs_sh0 h_B1_C1_s) (sh_5_0 55 79 110 38 6 206 261 _a _as 1 _b dt e3 zp (17 * sMB) (by decide) hs_sh0 h_B1_C1_sMB) (sh_5_0 24 32 31 24 2 80 104 _a _as 1 _b dt e3 zp (17 * t) (by decide) hs_sh0 h_B1_C1_t) (sh_5_0 1 1 0 0 0 2 3 _a _as 1 _b dt e3 zp v (by decide) hs_sh0 h_B1_C1_vB)
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
      rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  · by_cases hsh1 : 1 ≤ _b
    · let _bs := _b - 1
      have hs_sh1 : _b = _bs + 1 := (Nat.sub_add_cancel hsh1).symm
      have hc := cert_B1_C1sh1_halo _a _bs dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v (sh_5_1 19 31 55 19 3 86 117 _a _b _bs 1 dt e3 zp (17 * Mt1) (by decide) hs_sh1 h_B1_C1_Mt1) (sh_5_1 1 2 0 0 0 3 5 _a _b _bs 1 dt e3 zp UB (by decide) hs_sh1 h_B1_C1_UB) (sh_5_1 6 11 18 16 1 36 47 _a _b _bs 1 dt e3 zp WRdt (by decide) hs_sh1 h_B1_C1_WRdt) (sh_5_1 43 63 86 43 5 132 195 _a _b _bs 1 dt e3 zp (17 * b2) (by decide) hs_sh1 h_B1_C1_b2) (sh_5_1 43 46 86 43 5 132 178 _a _b _bs 1 dt e3 zp (17 * dm) (by decide) hs_sh1 h_B1_C1_dm) (sh_5_1 43 46 86 43 5 115 161 _a _b _bs 1 dt e3 zp (17 * dmm) (by decide) hs_sh1 h_B1_C1_dmm) (sh_5_1 43 46 86 43 5 149 195 _a _b _bs 1 dt e3 zp (17 * dp) (by decide) hs_sh1 h_B1_C1_dp) (sh_5_1 36 48 55 19 3 120 168 _a _b _bs 1 dt e3 zp (17 * s) (by decide) hs_sh1 h_B1_C1_s) (sh_5_1 55 79 110 38 6 206 285 _a _b _bs 1 dt e3 zp (17 * sMB) (by decide) hs_sh1 h_B1_C1_sMB) (sh_5_1 24 32 31 24 2 80 112 _a _b _bs 1 dt e3 zp (17 * t) (by decide) hs_sh1 h_B1_C1_t) (sh_5_1 1 1 0 0 0 2 3 _a _b _bs 1 dt e3 zp v (by decide) hs_sh1 h_B1_C1_vB)
      have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
        rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
      exact int_unscale 24137569 (by decide) 0 _ h1
    · by_cases hsh2 : 1 ≤ dt
      · let dts := dt - 1
        have hs_sh2 : dt = dts + 1 := (Nat.sub_add_cancel hsh2).symm
        have hc := cert_B1_C1sh2_halo _a _b dts e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v (sh_5_2 19 31 55 19 3 86 141 _a _b dt dts 1 e3 zp (17 * Mt1) (by decide) hs_sh2 h_B1_C1_Mt1) (sh_5_2 1 2 0 0 0 3 3 _a _b dt dts 1 e3 zp UB (by decide) hs_sh2 h_B1_C1_UB) (sh_5_2 6 11 18 16 1 36 54 _a _b dt dts 1 e3 zp WRdt (by decide) hs_sh2 h_B1_C1_WRdt) (sh_5_2 43 63 86 43 5 132 218 _a _b dt dts 1 e3 zp (17 * b2) (by decide) hs_sh2 h_B1_C1_b2) (sh_5_2 43 46 86 43 5 132 218 _a _b dt dts 1 e3 zp (17 * dm) (by decide) hs_sh2 h_B1_C1_dm) (sh_5_2 43 46 86 43 5 115 201 _a _b dt dts 1 e3 zp (17 * dmm) (by decide) hs_sh2 h_B1_C1_dmm) (sh_5_2 43 46 86 43 5 149 235 _a _b dt dts 1 e3 zp (17 * dp) (by decide) hs_sh2 h_B1_C1_dp) (sh_5_2 36 48 55 19 3 120 175 _a _b dt dts 1 e3 zp (17 * s) (by decide) hs_sh2 h_B1_C1_s) (sh_5_2 55 79 110 38 6 206 316 _a _b dt dts 1 e3 zp (17 * sMB) (by decide) hs_sh2 h_B1_C1_sMB) (sh_5_2 24 32 31 24 2 80 111 _a _b dt dts 1 e3 zp (17 * t) (by decide) hs_sh2 h_B1_C1_t) (sh_5_2 1 1 0 0 0 2 2 _a _b dt dts 1 e3 zp v (by decide) hs_sh2 h_B1_C1_vB)
        have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
          rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
        exact int_unscale 24137569 (by decide) 0 _ h1
      · by_cases hsh3 : 1 ≤ e3
        · let e3s := e3 - 1
          have hs_sh3 : e3 = e3s + 1 := (Nat.sub_add_cancel hsh3).symm
          have hc := cert_B1_C1sh3_halo _a _b dt e3s zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v (sh_5_3 19 31 55 19 3 86 105 _a _b dt e3 e3s 1 zp (17 * Mt1) (by decide) hs_sh3 h_B1_C1_Mt1) (sh_5_3 1 2 0 0 0 3 3 _a _b dt e3 e3s 1 zp UB (by decide) hs_sh3 h_B1_C1_UB) (sh_5_3 6 11 18 16 1 36 52 _a _b dt e3 e3s 1 zp WRdt (by decide) hs_sh3 h_B1_C1_WRdt) (sh_5_3 43 63 86 43 5 132 175 _a _b dt e3 e3s 1 zp (17 * b2) (by decide) hs_sh3 h_B1_C1_b2) (sh_5_3 43 46 86 43 5 132 175 _a _b dt e3 e3s 1 zp (17 * dm) (by decide) hs_sh3 h_B1_C1_dm) (sh_5_3 43 46 86 43 5 115 158 _a _b dt e3 e3s 1 zp (17 * dmm) (by decide) hs_sh3 h_B1_C1_dmm) (sh_5_3 43 46 86 43 5 149 192 _a _b dt e3 e3s 1 zp (17 * dp) (by decide) hs_sh3 h_B1_C1_dp) (sh_5_3 36 48 55 19 3 120 139 _a _b dt e3 e3s 1 zp (17 * s) (by decide) hs_sh3 h_B1_C1_s) (sh_5_3 55 79 110 38 6 206 244 _a _b dt e3 e3s 1 zp (17 * sMB) (by decide) hs_sh3 h_B1_C1_sMB) (sh_5_3 24 32 31 24 2 80 104 _a _b dt e3 e3s 1 zp (17 * t) (by decide) hs_sh3 h_B1_C1_t) (sh_5_3 1 1 0 0 0 2 2 _a _b dt e3 e3s 1 zp v (by decide) hs_sh3 h_B1_C1_vB)
          have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
            rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
          exact int_unscale 24137569 (by decide) 0 _ h1
        · by_cases hsh4 : 1 ≤ zp
          · let zps := zp - 1
            have hs_sh4 : zp = zps + 1 := (Nat.sub_add_cancel hsh4).symm
            have hc := cert_B1_C1sh4_halo _a _b dt e3 zps (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v (sh_5_4 19 31 55 19 3 86 89 _a _b dt e3 zp zps 1 (17 * Mt1) (by decide) hs_sh4 h_B1_C1_Mt1) (sh_5_4 1 2 0 0 0 3 3 _a _b dt e3 zp zps 1 UB (by decide) hs_sh4 h_B1_C1_UB) (sh_5_4 6 11 18 16 1 36 37 _a _b dt e3 zp zps 1 WRdt (by decide) hs_sh4 h_B1_C1_WRdt) (sh_5_4 43 63 86 43 5 132 137 _a _b dt e3 zp zps 1 (17 * b2) (by decide) hs_sh4 h_B1_C1_b2) (sh_5_4 43 46 86 43 5 132 137 _a _b dt e3 zp zps 1 (17 * dm) (by decide) hs_sh4 h_B1_C1_dm) (sh_5_4 43 46 86 43 5 115 120 _a _b dt e3 zp zps 1 (17 * dmm) (by decide) hs_sh4 h_B1_C1_dmm) (sh_5_4 43 46 86 43 5 149 154 _a _b dt e3 zp zps 1 (17 * dp) (by decide) hs_sh4 h_B1_C1_dp) (sh_5_4 36 48 55 19 3 120 123 _a _b dt e3 zp zps 1 (17 * s) (by decide) hs_sh4 h_B1_C1_s) (sh_5_4 55 79 110 38 6 206 212 _a _b dt e3 zp zps 1 (17 * sMB) (by decide) hs_sh4 h_B1_C1_sMB) (sh_5_4 24 32 31 24 2 80 82 _a _b dt e3 zp zps 1 (17 * t) (by decide) hs_sh4 h_B1_C1_t) (sh_5_4 1 1 0 0 0 2 2 _a _b dt e3 zp zps 1 v (by decide) hs_sh4 h_B1_C1_vB)
            have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              rw [hWRdt_eq] at hc; dsimp only [ba_lo, D1_lo]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1
          · exfalso
            have _ha0 : _a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh0))
            have _hb0 : _b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh1))
            have _hdt0 : dt = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh2))
            have _he30 : e3 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh3))
            have _hzp0 : zp = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsh4))
            have _hu0 : u = 0 := hb_eq ▸ _hb0
            have _hx0 : x0 = 0 := by rw [_hu0, Nat.sub_zero] at ha_eq; rw [← ha_eq, _ha0]
            rw [_hx0, _hu0, _hdt0, _he30, _hzp0] at h17k
            have hmod := congrArg (· % 17) h17k; rw [Nat.mul_mod_right] at hmod; exact absurd hmod (by decide)

theorem case3_43_4_regimeB_eps1_from_ep
    (t s w dm dt j r' s' α b2 dp dmm v Mt1 UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'pos : 0 < s') (hUB_pos : 0 < UB)
    (hs_add : s = Mt1 + v) (hs'_add : s' = Mt1 + α) (_hb2_pos : 1 ≤ b2) (_hdm_pos : 1 ≤ dm)
    (hMt1_pos : 1 ≤ Mt1) (hdt_lt : 2 * dt < dt3) (hU_ub : U_gap = UB)
    (_hdp_eq : dp = dm + 1) (_hdmm_eq : dmm + 1 = dm)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dmm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dp + dmm * dmm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm) (hα_eq : α + 1 = r')
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hD_pos : 0 < D)
    (hD1t_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2)
    (hS1t_pos : (1 : Int) ≤ 4 * dmm * t - 4 * b2)
    (hbqt_pos : (1 : Int) ≤ ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v))
    (hbat_pos : (1 : Int) ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm))
    (htailt : 0 ≤ (s : Int) * (4 * dmm * t - 4 * b2) - (4 * b2 * t - 4 * b2) * v)
    (jn jd : Nat) (hjd_pos : 0 < jd) (hjlo : jn ≤ j * jd)
    (rden Zp : Nat) (hrden_pos : 0 < rden) (hZp_le : Zp ≤ 2 * s') (hs'r : α * rden ≤ v * s') (W : Nat)
    (hD1lo : 1 ≤ (4 : Int) * b2 * jn - 4 * b2 * jd)
    (hS1lo : 1 ≤ (4 : Int) * dmm * jn - 4 * b2 * jd)
    (hwjlo : (w : Int) * jd ≤ jn * dm)
    (hbqlo : 1 ≤ ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * jn - (4 * b2 * dm - 4 * b2 * v) * jd)
    (hbalo : 1 ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * jn - (4 * s * b2 * dm - 4 * b2 * v * dm) * jd)
    (htaillo : 0 ≤ (s : Int) * (4 * dmm * jn - 4 * b2 * jd) - (4 * b2 * jn - 4 * b2 * jd) * v)
    (hgt : 0 ≤ (rden : Int) * (4 * dmm * t - 4 * b2) * W - 4 * v * (6 * t * (4 * b2 * t - 4 * b2) - 2 * Zp * (4 * dmm * t - 4 * b2)))
    (hglo : 0 ≤ (jd : Int) * rden * (4 * dmm * jn - 4 * b2 * jd) * W -
        4 * v * (6 * jn * (4 * b2 * jn - 4 * b2 * jd) - 2 * jd * Zp * (4 * dmm * jn - 4 * b2 * jd)))
    (hhqt : 0 ≤ 48 * (rden : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)) - UB * v * (W + 8 * dt3) * (4 * b2 * t - 4 * b2))
    (hhqlo : 0 ≤ 48 * (rden : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * jn - (4 * b2 * dm - 4 * b2 * v) * jd) -
        UB * v * (W + 8 * dt3) * (4 * b2 * jn - 4 * b2 * jd))
    (hhat : 0 ≤ 48 * (rden : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)) - s * UB * v * (W + 8 * dt3) * (4 * b2 * t - 4 * b2))
    (hhalo : 0 ≤ 48 * (rden : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * jn - (4 * s * b2 * dm - 4 * b2 * v * dm) * jd) -
        s * UB * v * (W + 8 * dt3) * (4 * b2 * jn - 4 * b2 * jd)) :
    w ≤ j * dm ∧ 0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dmm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  let D1 : Int := 4 * b2 * j - 4 * b2
  let S1 : Int := 4 * dmm * j - 4 * b2
  let bq : Int := ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * j - (4 * b2 * dm - 4 * b2 * v)
  let ba : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * j - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have hjd_i : (0 : Int) < jd := Int.ofNat_lt.mpr hjd_pos
  have hjlo_i : (jn : Int) ≤ j * jd := by
    have := Int.ofNat_le.mpr hjlo; simp only [natCast_mul_eq] at this; exact this
  have hjt_i : (j : Int) ≤ t := Int.ofNat_le.mpr hjt
  have hw_jdm : w ≤ j * dm := by
    have hdm_nn : (0 : Int) ≤ dm := Int.natCast_nonneg dm
    have hj1 := Int.mul_le_mul_of_nonneg_right hjlo_i hdm_nn
    have h1 : (w : Int) * jd ≤ (j * jd) * dm := Int.le_trans hwjlo hj1
    have h2 : (jd : Int) * w ≤ jd * (j * dm) := by grind
    have h3 := int_unscale jd hjd_i w (j * dm) h2
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h3)
  have hD1_ge : (1 : Int) ≤ D1 := by
    have h := linear_pos_interp (4 * b2) (4 * b2) jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hD1t_pos)
    dsimp only [D1]; grind
  have hS1_ge : (1 : Int) ≤ S1 := by
    have h := linear_pos_interp (4 * dmm) (4 * b2) jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hS1t_pos)
    dsimp only [S1]; grind
  have hb2j_dmm : b2 ≤ j * dmm := by
    have : (4 : Int) * b2 ≤ 4 * (j * dmm) := by dsimp only [S1] at hS1_ge; grind
    have := int_unscale 4 (by decide) b2 (j * dmm) (by grind)
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact this)
  have hS_cast : (S_num : Int) = (s' : Int) * S1 := by
    rw [hS_eq, natCast_mul_eq, natCast_mul_eq, Int.ofNat_sub hb2j_dmm, natCast_mul_eq]
    dsimp only [S1]; grind
  have hS_pos : 0 < S_num := by
    have : (0 : Int) < S_num := by rw [hS_cast]; exact Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.lt_of_lt_of_le (by decide) hS1_ge)
    exact Int.ofNat_lt.mp this
  have hD_cast : (D : Int) = (j : Int) * D1 := int_D_b2_cast D b2 j (Nat.le_trans (by decide : 1 ≤ 2) hj2) hD_eq
  have htail_j : 0 ≤ (s : Int) * S1 - D1 * v := by
    have h := linear_nonneg_interp (4 * (s : Int) * dmm - 4 * b2 * v) (4 * (s : Int) * b2 - 4 * b2 * v)
      jn jd t j hjd_i hjlo_i hjt_i (by grind) (by grind)
    dsimp only [S1, D1]; grind
  have hs_c : (s : Int) = Mt1 + v := by rw [hs_add, natCast_add_eq]
  have hs'_c : (s' : Int) = Mt1 + α := by rw [hs'_add, natCast_add_eq]
  have hs_pos_nat : 0 < s := by rw [hs_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hv_pos_nat : 0 < v := Nat.lt_of_lt_of_le hα_pos hα_le_v
  have hj_pos_nat : 0 < j := Nat.lt_of_lt_of_le (by decide : 0 < 2) hj2
  have hDa_Sj : D * α ≤ S_num * j := by
    have h1 : D1 * v ≤ (s : Int) * S1 := Int.sub_nonneg.mp htail_j
    have h2 : D1 * (v * α) ≤ (s * α : Int) * S1 := by
      have := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg α); grind
    have hαs : (s * α : Int) ≤ v * s' := by
      have hid : (v : Int) * s' - s * α = Mt1 * (v - α) := by grind
      have hnn : (0 : Int) ≤ Mt1 * ((v : Int) - α) := Int.mul_nonneg (Int.natCast_nonneg Mt1) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
      exact Int.sub_nonneg.mp (hid ▸ hnn)
    have h3 : (s * α : Int) * S1 ≤ (v * s') * S1 := Int.mul_le_mul_of_nonneg_right hαs (Int.le_trans (by decide : (0 : Int) ≤ 1) hS1_ge)
    have h4 : (v : Int) * (D1 * α) ≤ v * (s' * S1) := by grind
    have h5 := int_unscale v (Int.ofNat_lt.mpr hv_pos_nat) (D1 * α) (s' * S1) h4
    have h5m := Int.mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg j)
    have h6 : (D : Int) * α ≤ S_num * j := by rw [hD_cast, hS_cast]; grind
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact h6)
  have hbq_ge : (1 : Int) ≤ bq := by
    have h := linear_pos_interp ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) (4 * b2 * dm - 4 * b2 * v)
      jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hbqt_pos)
    dsimp only [bq]; grind
  have hba_ge : (1 : Int) ≤ ba := by
    have h := linear_pos_interp ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) (4 * s * b2 * dm - 4 * b2 * v * dm)
      jn jd t j hjd_i hjlo_i hjt_i (by grind) (by exact hbat_pos)
    dsimp only [ba]; grind
  have h4bj_le : 4 * b2 * j * dm ≤ j * j * (b2 * dp + dmm * dmm) := by
    have hid : (j : Int) * j * (b2 * dp + dmm * dmm) - 4 * b2 * j * dm = j * bq + j * 4 * b2 * v * (j - 1) := by
      dsimp only [bq]; grind
    have ht1 : (0 : Int) ≤ j * bq := Int.mul_nonneg (Int.natCast_nonneg j) (Int.le_trans (by decide : (0 : Int) ≤ 1) hbq_ge)
    have ht2p : (0 : Int) ≤ j * 4 * b2 * v * (j - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.natCast_nonneg b2)) (Int.natCast_nonneg v))
        (Int.sub_nonneg.mpr (Int.ofNat_le.mpr (Nat.le_trans (by decide : 1 ≤ 2) hj2)))
    have hle_i : (4 * b2 * j * dm : Int) ≤ j * j * (b2 * dp + dmm * dmm) := Int.sub_nonneg.mp (hid ▸ Int.add_nonneg ht1 ht2p)
    exact Int.ofNat_le.mp (by simp only [natCast_add_eq, natCast_mul_eq] at hle_i ⊢; exact hle_i)
  have hlhs0_cast : (lhs0_num : Int) = (s' : Int) * (j * j * (b2 * dp + dmm * dmm) - 4 * b2 * j * dm) := by
    rw [hlhs0_eq, natCast_mul_eq, Int.ofNat_sub h4bj_le]
    simp only [natCast_add_eq, natCast_mul_eq]; grind
  have hB0_Q0_ge : (s' : Int) * j * bq ≤ (lhs0_num : Int) - Q0 * D := by
    rw [hlhs0_cast, hD_cast]
    have hQ0_c : (Q0 : Int) = (s' : Int) * α := by rw [hQ0_eq, ← hα_eq, Nat.add_sub_cancel, natCast_mul_eq]
    rw [hQ0_c]
    have hnonneg : (0 : Int) ≤ (s' : Int) * j * D1 * ((v : Int) - α) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg s') (Int.natCast_nonneg j)) (Int.le_trans (by decide : (0 : Int) ≤ 1) hD1_ge))
        (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
    dsimp only [D1, bq] at *; grind
  have hB0_Qa_eq : (s : Int) * ((lhs0_num : Int) - Qa * D) = (s' : Int) * j * ba + D * Mt1 * (v - α) * dm := by
    rw [hlhs0_cast, hD_cast]
    have hQa_c : (Qa : Int) = (α : Int) * dm := by rw [hQa_eq, natCast_mul_eq]
    rw [hQa_c]
    dsimp only [D1, ba]; grind
  have hQ0_lt : Q0 * D < lhs0_num := by
    have h0pos : (0 : Int) < (s' : Int) * j * bq :=
      Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr hj_pos_nat)) (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hbq_ge)
    have hdiff : (0 : Int) < (lhs0_num : Int) - Q0 * D := Int.lt_of_lt_of_le h0pos hB0_Q0_ge
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp hdiff)
  have hQa_lt : Qa * D < lhs0_num := by
    have h1 : (0 : Int) < (s' : Int) * j * ba :=
      Int.mul_pos (Int.mul_pos (Int.ofNat_lt.mpr hs'pos) (Int.ofNat_lt.mpr hj_pos_nat)) (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hba_ge)
    have h2 : (0 : Int) ≤ (D : Int) * Mt1 * (v - α) * dm :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg Mt1))
        (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.natCast_nonneg dm)
    have h3 : (0 : Int) < (s : Int) * ((lhs0_num : Int) - Qa * D) := by rw [hB0_Qa_eq]; exact Int.add_pos_of_pos_of_nonneg h1 h2
    have h4 := int_lt_unscale s (Int.ofNat_lt.mpr hs_pos_nat) 0 ((lhs0_num : Int) - Qa * D) (by grind)
    exact Int.ofNat_lt.mp (by simp only [natCast_mul_eq]; exact Int.sub_pos.mp h4)
  have hmax_lt : max Q0 Qa * D < lhs0_num := by
    by_cases hm : Q0 ≤ Qa
    · rw [Nat.max_eq_right hm]; exact hQa_lt
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hm)]; exact hQ0_lt
  have hmax_le : max Q0 Qa * D ≤ lhs0_num := Nat.le_of_lt hmax_lt
  refine ⟨hw_jdm, hS_pos, hDa_Sj, hmax_lt, ?_⟩
  have hB0_pos_nat : 0 < B0_num := by rw [hB0_eq]; exact Nat.sub_pos_of_lt hmax_lt
  have hj_pos_i : (0 : Int) < j := Int.ofNat_lt.mpr hj_pos_nat
  have hα_pos_i : (0 : Int) < α := Int.ofNat_lt.mpr hα_pos
  have hs'pos_i : (0 : Int) < s' := Int.ofNat_lt.mpr hs'pos
  have hUB_pos_i : (0 : Int) < UB := Int.ofNat_lt.mpr hUB_pos
  have hv_pos_i : (0 : Int) < v := Int.ofNat_lt.mpr hv_pos_nat
  have hrden_pos_i : (0 : Int) < rden := Int.ofNat_lt.mpr hrden_pos
  have hMt1_pos_i : (1 : Int) ≤ Mt1 := Int.ofNat_le.mpr hMt1_pos
  have hs_pos_i : (0 : Int) < s := Int.ofNat_lt.mpr hs_pos_nat
  have hW_nn : (0 : Int) ≤ W := Int.natCast_nonneg W
  have hvdc_nn : (0 : Int) ≤ 6 * 4 * v * (4 * b2) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg v)) (Int.mul_nonneg (by decide) (Int.natCast_nonneg b2))
  have hD_pos_i : (0 : Int) < D := Int.ofNat_lt.mpr hD_pos
  have hS_pos_i : (0 : Int) < S_num := Int.ofNat_lt.mpr hS_pos
  have hdt_lt_i : (2 : Int) * dt < dt3 := by
    have := Int.ofNat_lt.mpr hdt_lt; simp only [natCast_mul_eq] at this; exact this
  have hZp_le_i : (Zp : Int) ≤ 2 * s' := by
    have := Int.ofNat_le.mpr hZp_le; simp only [natCast_mul_eq] at this; exact this
  have hs'r_i : (α : Int) * rden ≤ v * s' := by
    have := Int.ofNat_le.mpr hs'r; simp only [natCast_mul_eq] at this; exact this
  have hS_cast' : (S_num : Int) = s' * (4 * (dmm : Int) * j - 4 * b2) := by
    dsimp only [S1] at hS_cast; grind
  have hglo' : 0 ≤ (jd : Int) * rden * (4 * dmm * jn - 4 * b2 * jd) * W -
      4 * v * (6 * jn * (4 * b2 * jn - 4 * b2 * jd) - 2 * jd * Zp * (4 * dmm * jn - 4 * b2 * jd)) := hglo
  have hgt_U : 0 ≤ (rden : Int) * S1_t * W - 4 * v * (6 * t * D1_t - 2 * Zp * S1_t) := hgt
  have hhqt_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * bq_t - 1 * (UB : Int) * v * (W + 2 * 4 * dt3) * D1_t := by
    dsimp only [bq_t, D1_t]; grind
  have hhqlo_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * jn - (4 * b2 * dm - 4 * b2 * v) * jd) -
      1 * (UB : Int) * v * (W + 2 * 4 * dt3) * (4 * b2 * jn - 4 * b2 * jd) := by
    grind
  have hhat_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * ba_t - (s : Int) * (UB : Int) * v * (W + 2 * 4 * dt3) * D1_t := by
    dsimp only [ba_t, D1_t]; grind
  have hhalo_U : 0 ≤ 12 * 4 * (rden : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * jn - (4 * s * b2 * dm - 4 * b2 * v * dm) * jd) -
      (s : Int) * (UB : Int) * v * (W + 2 * 4 * dt3) * (4 * b2 * jn - 4 * b2 * jd) := by
    grind
  by_cases hlow : 2 * S_num < 3 * D
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    have h4D_6D : 4 * D * S_num ≤ 6 * D * D := by
      have := Nat.mul_le_mul_left (2 * D) (Nat.le_of_lt hlow); grind
    simp only [natCast_add_eq, natCast_mul_eq, Int.ofNat_sub h4D_6D]
    by_cases hm : Q0 ≤ Qa
    · have hQa_le : Qa * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_right Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub hQa_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * ba ≤ s * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * Mt1 * (v - α) * dm :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg Mt1))
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.natCast_nonneg dm)
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := hB0_Qa_eq; grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t jn jd (4 * b2) (4 * b2) (4 * dmm) (4 * b2)
        ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) (4 * s * b2 * dm - 4 * b2 * v * dm)
        4 rden Zp W Mt1 UB v dt3 s' α dt s ba
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hrden_pos_i hMt1_pos_i hs_pos_i hvdc_nn hW_nn
        hD_cast hS_cast' hD_pos_i hS_pos_i hZp_le_i hs'r_i hBdef rfl
        (Int.le_trans (by decide : (0 : Int) ≤ 1) hba_ge) hgt_U hglo' hhat_U hhalo_U hdt_lt_i
      rw [hU_ub]; grind
    · have hQ0_le : Q0 * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub hQ0_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      have hbridge := case3_lowS_bridge D S_num B0_num j t jn jd (4 * b2) (4 * b2) (4 * dmm) (4 * b2)
        ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) (4 * b2 * dm - 4 * b2 * v)
        4 rden Zp W Mt1 UB v dt3 s' α dt 1 bq
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hrden_pos_i hMt1_pos_i (by decide) hvdc_nn hW_nn
        hD_cast hS_cast' hD_pos_i hS_pos_i hZp_le_i hs'r_i hBdef rfl
        (Int.le_trans (by decide : (0 : Int) ≤ 1) hbq_ge) hgt_U hglo' hhqt_U hhqlo_U hdt_lt_i
      rw [hU_ub]; grind
  · simp only [hlow, ↓reduceIte]
    apply Int.ofNat_lt.mp
    simp only [natCast_mul_eq]
    have h3D_2S : 3 * (D : Int) ≤ 2 * S_num := by
      have := Int.ofNat_le.mpr (Nat.le_of_not_lt hlow); simp only [natCast_mul_eq] at this; exact this
    by_cases hm : Q0 ≤ Qa
    · have hQa_le : Qa * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_right Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Qa * D := by
        rw [hB0_eq, Nat.max_eq_right hm, Int.ofNat_sub hQa_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * ba ≤ s * B0_num := by
        have h2 : (0 : Int) ≤ (D : Int) * Mt1 * (v - α) * dm :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg Mt1))
            (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))) (Int.natCast_nonneg dm)
        rw [hB0_eq_i]; exact Int.le_of_sub_nonneg (by have := hB0_Qa_eq; grind)
      have hbridge := case3_highS_of_h D S_num B0_num j t jn jd (4 * b2) (4 * b2)
        ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) (4 * s * b2 * dm - 4 * b2 * v * dm) 4 rden W Mt1 UB v dt3 s' α dt s ba
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hMt1_pos_i hs_pos_i hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide : (0 : Int) ≤ 1) hba_ge) h3D_2S hs'r_i hBdef rfl
        hhat_U hhalo_U hdt_lt_i
      rw [hU_ub]; grind
    · have hQ0_le : Q0 * D ≤ lhs0_num := Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmax_le
      have hB0_eq_i : (B0_num : Int) = (lhs0_num : Int) - Q0 * D := by
        rw [hB0_eq, Nat.max_eq_left (Nat.le_of_not_ge hm), Int.ofNat_sub hQ0_le]; simp only [natCast_mul_eq]
      have hBdef : (s' : Int) * j * bq ≤ 1 * (B0_num : Int) := by rw [hB0_eq_i]; exact Int.le_trans hB0_Q0_ge (by grind)
      have hbridge := case3_highS_of_h D S_num B0_num j t jn jd (4 * b2) (4 * b2)
        ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) (4 * b2 * dm - 4 * b2 * v) 4 rden W Mt1 UB v dt3 s' α dt 1 bq
        hjd_i hjlo_i hjt_i hj_pos_i hα_pos_i hs'pos_i hUB_pos_i hv_pos_i
        (by decide) hMt1_pos_i (by decide) hW_nn hD_cast
        hD_pos_i hS_pos_i (Int.le_trans (by decide : (0 : Int) ≤ 1) hbq_ge) h3D_2S hs'r_i hBdef rfl
        hhqt_U hhqlo_U hdt_lt_i
      rw [hU_ub]; grind

theorem case3_43_4_regimeB_eps1_BrR
    (k dt e3 t s w dm j r' s' α b2 dp dmm x0 u v zp _Mt Mt1 sMB UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap tmS17 : Nat)
    (h17k : 17 * k = 12 * x0 + 4 * u + 24 * dt + 12 * e3 + zp + 40)
    (hU_ub : U_gap = UB)
    (h_B1_t : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t)
    (h_B1_s : 36 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s)
    (h_B1_dm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm)
    (h_B1_w : 86 * x0 + 23 * u + 172 * dt + 86 * e3 + 10 * zp + 281 = 17 * w)
    (h_B1_Mt1 : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1)
    (h_B1_sMB : 55 * x0 + 24 * u + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB)
    (h_B1_vB : 1 * x0 + 0 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (h_B1_UB : 1 * x0 + 1 * u + 0 * dt + 0 * e3 + 0 * zp + 3 = UB)
    (_h_B1_dt3 : 0 * x0 + 0 * u + 2 * dt + 0 * e3 + 0 * zp + 3 = dt3)
    (h_B1_tmS : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS17)
    (h_B1_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * b2)
    (h_B1_dp : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * dp)
    (h_B1_dmm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 115 = 17 * dmm)
    (hts' : t * s' ≤ s * j) (hj2 : 2 ≤ j) (hjt : j ≤ t) (ht2 : 2 ≤ t)
    (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'pos : 0 < s') (hUB_pos : 0 < UB)
    (hs_add : s = Mt1 + v) (hs'_add : s' = Mt1 + α) (hsMB_eq : sMB = s + Mt1)
    (hb2_pos : 1 ≤ b2) (hdm_pos : 1 ≤ dm) (hMt1_pos : 1 ≤ Mt1) (hdt_lt : 2 * dt < dt3)
    (htmS17 : 17 * (t - 1) = tmS17) (hdt3_eq : dt3 = 2 * dt + 3) (hv_eq : v = x0 + 2)
    (hdp_eq : dp = dm + 1) (hdmm_eq : dmm + 1 = dm)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dmm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dp + dmm * dmm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm) (hα_eq : α + 1 = r')
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hD_pos : 0 < D)
    (hD1t_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2)
    (hS1t_pos : (1 : Int) ≤ 4 * dmm * t - 4 * b2)
    (hbqt_pos : (1 : Int) ≤ ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v))
    (hbat_pos : (1 : Int) ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm))
    (htailt : 0 ≤ (s : Int) * (4 * dmm * t - 4 * b2) - (4 * b2 * t - 4 * b2) * v)
    (hBrR : v ≤ 2 * α) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dmm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have hs'2_ge : sMB ≤ 2 * s' := by
    rw [hsMB_eq, hs_add, hs'_add, Nat.add_right_comm, Nat.mul_add, Nat.two_mul Mt1]
    exact Nat.add_le_add_left hBrR (Mt1 + Mt1)
  have hjlo : t * sMB ≤ 2 * s * j := by
    have h1 := Nat.mul_le_mul_left t hs'2_ge
    have h2 := Nat.mul_le_mul_left 2 hts'
    grind
  have hαs_le : α * s ≤ v * s' := by
    have hs'_c : (s' : Int) = Mt1 + α := by rw [hs'_add, natCast_add_eq]
    have hs_c : (s : Int) = Mt1 + v := by rw [hs_add, natCast_add_eq]
    have hid : (v : Int) * s' - α * s = Mt1 * (v - α) := by grind
    have hnn : (0 : Int) ≤ Mt1 * ((v : Int) - α) := Int.mul_nonneg (Int.natCast_nonneg Mt1) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr hα_le_v))
    exact Int.ofNat_le.mp (by simp only [natCast_mul_eq]; exact Int.sub_nonneg.mp (hid ▸ hnn))
  have hsMB_2s' : sMB ≤ 2 * s' := hs'2_ge
  have hD1_lo : (1 : Int) ≤ 4 * b2 * (t * sMB) - 4 * b2 * (2 * s) := by
    have hc := cert_B1_BrR_D1 x0 u dt e3 zp (17 * b2) (17 * s) (17 * sMB) (17 * t) h_B1_b2 h_B1_s h_B1_sMB h_B1_t
    have h1 : (0 : Int) < 4913 * (4 * (b2 : Int) * (t * sMB) - 4 * b2 * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hS1_lo : (1 : Int) ≤ 4 * dmm * (t * sMB) - 4 * b2 * (2 * s) := by
    have hc := cert_B1_BrR_S1 x0 u dt e3 zp (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) h_B1_b2 h_B1_dmm h_B1_s h_B1_sMB h_B1_t
    have h1 : (0 : Int) < 4913 * (4 * (dmm : Int) * (t * sMB) - 4 * b2 * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hwj_lo : (w : Int) * (2 * s) ≤ (t * sMB) * dm := by
    have hc := cert_B1_BrR_wj x0 u dt e3 zp (17 * dm) (17 * s) (17 * sMB) (17 * t) (17 * w) h_B1_dm h_B1_s h_B1_sMB h_B1_t h_B1_w
    have h1 : (4913 : Int) * ((w : Int) * (2 * s)) ≤ 4913 * ((t * sMB : Int) * dm) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 4913 (by decide) _ _ h1
  have hbq_lo : (1 : Int) ≤ ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s) := by
    have hc := cert_B1_BrR_bqlo x0 u dt e3 zp (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_s h_B1_sMB h_B1_t h_B1_vB
    have h1 : (0 : Int) < 83521 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have hba_lo : (1 : Int) ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s) := by
    have hc := cert_B1_BrR_balo x0 u dt e3 zp (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_s h_B1_sMB h_B1_t h_B1_vB
    have h1 : (0 : Int) < 1419857 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 1419857 (by decide) 0 _ h1
  have htail_lo : 0 ≤ (s : Int) * (4 * dmm * (t * sMB) - 4 * b2 * (2 * s)) - (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) * v := by
    have hc := cert_B1_BrR_taillo x0 u dt e3 zp (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) v h_B1_b2 h_B1_dmm h_B1_s h_B1_sMB h_B1_t h_B1_vB
    have h1 : (83521 : Int) * 0 ≤ 83521 * ((s : Int) * (4 * dmm * (t * sMB) - 4 * b2 * (2 * s)) - (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) * v) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 83521 (by decide) 0 _ h1
  have hsubcone : ∃ W : Nat,
      (0 ≤ (s : Int) * S1_t * W - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) ∧
      (0 ≤ (2 * (s : Int)) * s * (4 * dmm * (t * sMB) - 4 * b2 * (2 * s)) * W -
        4 * v * (6 * (t * sMB) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) - 2 * (2 * (s : Int)) * sMB * (4 * dmm * (t * sMB) - 4 * b2 * (2 * s)))) ∧
      (0 ≤ 48 * (s : Int) * Mt1 * bq_t - UB * v * (W + 8 * dt3) * D1_t) ∧
      (0 ≤ 48 * (s : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s)) -
        UB * v * (W + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s))) ∧
      (0 ≤ 48 * (Mt1 : Int) * ba_t - UB * v * (W + 8 * dt3) * D1_t) ∧
      (0 ≤ 48 * (Mt1 : Int) * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) -
        UB * v * (W + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s))) := by
    let D1_lo : Int := 4 * b2 * (t * sMB) - 4 * b2 * (2 * s)
    let S1_lo : Int := 4 * dmm * (t * sMB) - 4 * b2 * (2 * s)
    let bq_lo : Int := ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * sMB) - (4 * b2 * dm - 4 * b2 * v) * (2 * s)
    let ba_lo : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)
    by_cases hC1 : u ≤ x0
    · let _a := x0 - u
      let _b := u
      let WR := 6 * v + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 0
      let WRdt := WR + 8 * dt3
      obtain ⟨h_rx0_B1_C1, h_ru_B1_C1⟩ := reparam_C1 x0 u _a _b hC1 rfl rfl
      have h_WR_x0_B1_C1 : 6 * x0 + 5 * u + 2 * dt + 16 * e3 + 1 * zp + 12 = WR := mk_WR_x0 6 5 2 16 1 0 x0 u dt e3 zp v WR hv_eq rfl
      have h_WRdt_x0_B1_C1 : 6 * x0 + 5 * u + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := mk_WRdt_x0 6 5 2 16 1 12 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B1_C1 rfl hdt3_eq
      have h_B1_C1_Mt1 : 19 * _a + 31 * _b + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 19 31 86 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_Mt1
      have h_B1_C1_UB : 1 * _a + 2 * _b + 0 * dt + 0 * e3 + 0 * zp + 3 = UB := subcone_lin_5 1 1 0 0 0 3 1 2 3 1 1 0 1 0 x0 u _a _b dt e3 zp (UB) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_UB
      have h_B1_C1_WR : 6 * _a + 11 * _b + 2 * dt + 16 * e3 + 1 * zp + 12 = WR := subcone_lin_5 6 5 2 16 1 12 6 11 12 1 1 0 1 0 x0 u _a _b dt e3 zp (WR) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_WR_x0_B1_C1
      have h_B1_C1_WRdt : 6 * _a + 11 * _b + 18 * dt + 16 * e3 + 1 * zp + 36 = WRdt := subcone_lin_5 6 5 18 16 1 36 6 11 36 1 1 0 1 0 x0 u _a _b dt e3 zp (WRdt) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_WRdt_x0_B1_C1
      have h_B1_C1_b2 : 43 * _a + 63 * _b + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * b2 := subcone_lin_5 43 20 86 43 5 132 43 63 132 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_b2
      have h_B1_C1_dm : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 43 46 132 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_dm
      have h_B1_C1_dmm : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 115 = 17 * dmm := subcone_lin_5 43 3 86 43 5 115 43 46 115 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dmm) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_dmm
      have h_B1_C1_dp : 43 * _a + 46 * _b + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * dp := subcone_lin_5 43 3 86 43 5 149 43 46 149 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * dp) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_dp
      have h_B1_C1_s : 36 * _a + 48 * _b + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s := subcone_lin_5 36 12 55 19 3 120 36 48 120 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * s) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_s
      have h_B1_C1_sMB : 55 * _a + 79 * _b + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 55 79 206 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_sMB
      have h_B1_C1_t : 24 * _a + 32 * _b + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t := subcone_lin_5 24 8 31 24 2 80 24 32 80 1 1 0 1 0 x0 u _a _b dt e3 zp (17 * t) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_t
      have h_B1_C1_tmS : 24 * _a + 32 * _b + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS17 := subcone_lin_5 24 8 31 24 2 63 24 32 63 1 1 0 1 0 x0 u _a _b dt e3 zp (tmS17) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_tmS
      have h_B1_C1_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 0 1 0 x0 u _a _b dt e3 zp (v) h_rx0_B1_C1 h_ru_B1_C1 (by decide) (by decide) (by decide) h_B1_vB
      refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hc := cert_B1_C1_gt _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B1_C1_WR h_B1_C1_b2 h_B1_C1_dmm h_B1_C1_s h_B1_C1_sMB h_B1_C1_t h_B1_C1_tmS h_B1_C1_vB
        rw [← htmS17] at hc
        have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
          dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
        exact int_unscale 4913 (by decide) 0 _ h1
      · have hc := cert_B1_C1_glo _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) v h_B1_C1_WR h_B1_C1_b2 h_B1_C1_dmm h_B1_C1_s h_B1_C1_sMB h_B1_C1_t h_B1_C1_vB
        have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
            4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
          dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
        exact int_unscale 1419857 (by decide) 0 _ h1
      · have hc := cert_B1_C1_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C1_Mt1 h_B1_C1_UB h_B1_C1_WRdt h_B1_C1_b2 h_B1_C1_dm h_B1_C1_dmm h_B1_C1_dp h_B1_C1_s h_B1_C1_t h_B1_C1_tmS h_B1_C1_vB
        rw [← htmS17] at hc
        have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
          dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
        exact int_unscale 1419857 (by decide) 0 _ h1
      · have hc := cert_B1_C1_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_C1_Mt1 h_B1_C1_UB h_B1_C1_WRdt h_B1_C1_b2 h_B1_C1_dm h_B1_C1_dmm h_B1_C1_dp h_B1_C1_s h_B1_C1_sMB h_B1_C1_t h_B1_C1_vB
        have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
          dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
        exact int_unscale 24137569 (by decide) 0 _ h1
      · have hc := cert_B1_C1_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C1_Mt1 h_B1_C1_UB h_B1_C1_WRdt h_B1_C1_b2 h_B1_C1_dm h_B1_C1_dmm h_B1_C1_dp h_B1_C1_s h_B1_C1_t h_B1_C1_tmS h_B1_C1_vB
        rw [← htmS17] at hc
        have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
          dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
        exact int_unscale 1419857 (by decide) 0 _ h1
      · exact case3_43_4_regimeB_eps1_C1_halo k x0 u dt e3 zp t s dm Mt1 sMB UB v dt3 b2 dp dmm _a _b WR WRdt
          h17k hC1 hv_eq rfl rfl rfl rfl hdt3_eq
          h_B1_t h_B1_s h_B1_dm h_B1_Mt1 h_B1_sMB h_B1_vB h_B1_UB h_B1_b2 h_B1_dp h_B1_dmm
    · by_cases hC2 : u ≤ 2 * x0 + 1
      · let _a := 2 * x0 + 1 - u
        let _b := u - x0 - 1
        let WR := 6 * v + 6 * u + 2 * dt + 16 * e3 + 1 * zp + 12
        let WRdt := WR + 8 * dt3
        obtain ⟨h_rx0_B1_C2, h_ru_B1_C2⟩ := reparam_C2 x0 u _a _b hC1 hC2 rfl rfl
        have h_WR_x0_B1_C2 : 6 * x0 + 6 * u + 2 * dt + 16 * e3 + 1 * zp + 24 = WR := mk_WR_x0 6 6 2 16 1 12 x0 u dt e3 zp v WR hv_eq rfl
        have h_WRdt_x0_B1_C2 : 6 * x0 + 6 * u + 18 * dt + 16 * e3 + 1 * zp + 48 = WRdt := mk_WRdt_x0 6 6 2 16 1 24 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B1_C2 rfl hdt3_eq
        have h_B1_C2_Mt1 : 31 * _a + 43 * _b + 55 * dt + 19 * e3 + 3 * zp + 98 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 31 43 98 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_Mt1
        have h_B1_C2_UB : 2 * _a + 3 * _b + 0 * dt + 0 * e3 + 0 * zp + 4 = UB := subcone_lin_5 1 1 0 0 0 3 2 3 4 1 1 1 2 1 x0 u _a _b dt e3 zp (UB) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_UB
        have h_B1_C2_WR : 12 * _a + 18 * _b + 2 * dt + 16 * e3 + 1 * zp + 30 = WR := subcone_lin_5 6 6 2 16 1 24 12 18 30 1 1 1 2 1 x0 u _a _b dt e3 zp (WR) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_WR_x0_B1_C2
        have h_B1_C2_WRdt : 12 * _a + 18 * _b + 18 * dt + 16 * e3 + 1 * zp + 54 = WRdt := subcone_lin_5 6 6 18 16 1 48 12 18 54 1 1 1 2 1 x0 u _a _b dt e3 zp (WRdt) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_WRdt_x0_B1_C2
        have h_B1_C2_b2 : 63 * _a + 83 * _b + 86 * dt + 43 * e3 + 5 * zp + 152 = 17 * b2 := subcone_lin_5 43 20 86 43 5 132 63 83 152 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_b2
        have h_B1_C2_dm : 46 * _a + 49 * _b + 86 * dt + 43 * e3 + 5 * zp + 135 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 46 49 135 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_dm
        have h_B1_C2_dmm : 46 * _a + 49 * _b + 86 * dt + 43 * e3 + 5 * zp + 118 = 17 * dmm := subcone_lin_5 43 3 86 43 5 115 46 49 118 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * dmm) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_dmm
        have h_B1_C2_dp : 46 * _a + 49 * _b + 86 * dt + 43 * e3 + 5 * zp + 152 = 17 * dp := subcone_lin_5 43 3 86 43 5 149 46 49 152 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * dp) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_dp
        have h_B1_C2_s : 48 * _a + 60 * _b + 55 * dt + 19 * e3 + 3 * zp + 132 = 17 * s := subcone_lin_5 36 12 55 19 3 120 48 60 132 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * s) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_s
        have h_B1_C2_sMB : 79 * _a + 103 * _b + 110 * dt + 38 * e3 + 6 * zp + 230 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 79 103 230 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_sMB
        have h_B1_C2_t : 32 * _a + 40 * _b + 31 * dt + 24 * e3 + 2 * zp + 88 = 17 * t := subcone_lin_5 24 8 31 24 2 80 32 40 88 1 1 1 2 1 x0 u _a _b dt e3 zp (17 * t) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_t
        have h_B1_C2_tmS : 32 * _a + 40 * _b + 31 * dt + 24 * e3 + 2 * zp + 71 = tmS17 := subcone_lin_5 24 8 31 24 2 63 32 40 71 1 1 1 2 1 x0 u _a _b dt e3 zp (tmS17) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_tmS
        have h_B1_C2_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 1 2 1 x0 u _a _b dt e3 zp (v) h_rx0_B1_C2 h_ru_B1_C2 (by decide) (by decide) (by decide) h_B1_vB
        refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hc := cert_B1_C2_gt _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B1_C2_WR h_B1_C2_b2 h_B1_C2_dmm h_B1_C2_s h_B1_C2_sMB h_B1_C2_t h_B1_C2_tmS h_B1_C2_vB
          rw [← htmS17] at hc
          have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
            dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
          exact int_unscale 4913 (by decide) 0 _ h1
        · have hc := cert_B1_C2_glo _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) v h_B1_C2_WR h_B1_C2_b2 h_B1_C2_dmm h_B1_C2_s h_B1_C2_sMB h_B1_C2_t h_B1_C2_vB
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
              4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
            dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
          exact int_unscale 1419857 (by decide) 0 _ h1
        · have hc := cert_B1_C2_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C2_Mt1 h_B1_C2_UB h_B1_C2_WRdt h_B1_C2_b2 h_B1_C2_dm h_B1_C2_dmm h_B1_C2_dp h_B1_C2_s h_B1_C2_t h_B1_C2_tmS h_B1_C2_vB
          rw [← htmS17] at hc
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
            dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
          exact int_unscale 1419857 (by decide) 0 _ h1
        · have hc := cert_B1_C2_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_C2_Mt1 h_B1_C2_UB h_B1_C2_WRdt h_B1_C2_b2 h_B1_C2_dm h_B1_C2_dmm h_B1_C2_dp h_B1_C2_s h_B1_C2_sMB h_B1_C2_t h_B1_C2_vB
          have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
            dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
          exact int_unscale 24137569 (by decide) 0 _ h1
        · have hc := cert_B1_C2_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C2_Mt1 h_B1_C2_UB h_B1_C2_WRdt h_B1_C2_b2 h_B1_C2_dm h_B1_C2_dmm h_B1_C2_dp h_B1_C2_s h_B1_C2_t h_B1_C2_tmS h_B1_C2_vB
          rw [← htmS17] at hc
          have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
            dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
          exact int_unscale 1419857 (by decide) 0 _ h1
        · have hc_halo := cert_B1_C2_halo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_C2_Mt1 h_B1_C2_UB h_B1_C2_WRdt h_B1_C2_b2 h_B1_C2_dm h_B1_C2_dmm h_B1_C2_dp h_B1_C2_s h_B1_C2_sMB h_B1_C2_t h_B1_C2_vB
          have h1_halo : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
            dsimp only [ba_lo, D1_lo]; dsimp only [WRdt] at hc_halo; simp only [natCast_add_eq, natCast_mul_eq] at hc_halo ⊢; grind
          exact int_unscale 24137569 (by decide) 0 _ h1_halo
      · by_cases hC3a : u ≤ 3 * x0 + 2
        · let _a := 3 * x0 + 2 - u
          let _b := u - 2 * x0 - 2
          let WR := 11 * v + 4 * u + 2 * dt + 16 * e3 + 1 * zp + 20
          let WRdt := WR + 8 * dt3
          obtain ⟨h_rx0_B1_C3a, h_ru_B1_C3a⟩ := reparam_C3a x0 u _a _b hC2 hC3a rfl rfl
          have h_WR_x0_B1_C3a : 11 * x0 + 4 * u + 2 * dt + 16 * e3 + 1 * zp + 42 = WR := mk_WR_x0 11 4 2 16 1 20 x0 u dt e3 zp v WR hv_eq rfl
          have h_WRdt_x0_B1_C3a : 11 * x0 + 4 * u + 18 * dt + 16 * e3 + 1 * zp + 66 = WRdt := mk_WRdt_x0 11 4 2 16 1 42 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B1_C3a rfl hdt3_eq
          have h_B1_C3a_Mt1 : 43 * _a + 55 * _b + 55 * dt + 19 * e3 + 3 * zp + 110 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 43 55 110 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_Mt1
          have h_B1_C3a_UB : 3 * _a + 4 * _b + 0 * dt + 0 * e3 + 0 * zp + 5 = UB := subcone_lin_5 1 1 0 0 0 3 3 4 5 1 1 2 3 2 x0 u _a _b dt e3 zp (UB) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_UB
          have h_B1_C3a_WR : 19 * _a + 23 * _b + 2 * dt + 16 * e3 + 1 * zp + 50 = WR := subcone_lin_5 11 4 2 16 1 42 19 23 50 1 1 2 3 2 x0 u _a _b dt e3 zp (WR) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_WR_x0_B1_C3a
          have h_B1_C3a_WRdt : 19 * _a + 23 * _b + 18 * dt + 16 * e3 + 1 * zp + 74 = WRdt := subcone_lin_5 11 4 18 16 1 66 19 23 74 1 1 2 3 2 x0 u _a _b dt e3 zp (WRdt) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_WRdt_x0_B1_C3a
          have h_B1_C3a_b2 : 83 * _a + 103 * _b + 86 * dt + 43 * e3 + 5 * zp + 172 = 17 * b2 := subcone_lin_5 43 20 86 43 5 132 83 103 172 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_b2
          have h_B1_C3a_dm : 49 * _a + 52 * _b + 86 * dt + 43 * e3 + 5 * zp + 138 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 49 52 138 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_dm
          have h_B1_C3a_dmm : 49 * _a + 52 * _b + 86 * dt + 43 * e3 + 5 * zp + 121 = 17 * dmm := subcone_lin_5 43 3 86 43 5 115 49 52 121 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * dmm) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_dmm
          have h_B1_C3a_dp : 49 * _a + 52 * _b + 86 * dt + 43 * e3 + 5 * zp + 155 = 17 * dp := subcone_lin_5 43 3 86 43 5 149 49 52 155 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * dp) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_dp
          have h_B1_C3a_s : 60 * _a + 72 * _b + 55 * dt + 19 * e3 + 3 * zp + 144 = 17 * s := subcone_lin_5 36 12 55 19 3 120 60 72 144 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * s) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_s
          have h_B1_C3a_sMB : 103 * _a + 127 * _b + 110 * dt + 38 * e3 + 6 * zp + 254 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 103 127 254 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_sMB
          have h_B1_C3a_t : 40 * _a + 48 * _b + 31 * dt + 24 * e3 + 2 * zp + 96 = 17 * t := subcone_lin_5 24 8 31 24 2 80 40 48 96 1 1 2 3 2 x0 u _a _b dt e3 zp (17 * t) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_t
          have h_B1_C3a_tmS : 40 * _a + 48 * _b + 31 * dt + 24 * e3 + 2 * zp + 79 = tmS17 := subcone_lin_5 24 8 31 24 2 63 40 48 79 1 1 2 3 2 x0 u _a _b dt e3 zp (tmS17) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_tmS
          have h_B1_C3a_vB : 1 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 1 2 1 1 2 3 2 x0 u _a _b dt e3 zp (v) h_rx0_B1_C3a h_ru_B1_C3a (by decide) (by decide) (by decide) h_B1_vB
          refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hc := cert_B1_C3a_gt _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B1_C3a_WR h_B1_C3a_b2 h_B1_C3a_dmm h_B1_C3a_s h_B1_C3a_sMB h_B1_C3a_t h_B1_C3a_tmS h_B1_C3a_vB
            rw [← htmS17] at hc
            have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
              dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 4913 (by decide) 0 _ h1
          · have hc := cert_B1_C3a_glo _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) v h_B1_C3a_WR h_B1_C3a_b2 h_B1_C3a_dmm h_B1_C3a_s h_B1_C3a_sMB h_B1_C3a_t h_B1_C3a_vB
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
                4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
              dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B1_C3a_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C3a_Mt1 h_B1_C3a_UB h_B1_C3a_WRdt h_B1_C3a_b2 h_B1_C3a_dm h_B1_C3a_dmm h_B1_C3a_dp h_B1_C3a_s h_B1_C3a_t h_B1_C3a_tmS h_B1_C3a_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B1_C3a_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_C3a_Mt1 h_B1_C3a_UB h_B1_C3a_WRdt h_B1_C3a_b2 h_B1_C3a_dm h_B1_C3a_dmm h_B1_C3a_dp h_B1_C3a_s h_B1_C3a_sMB h_B1_C3a_t h_B1_C3a_vB
            have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1
          · have hc := cert_B1_C3a_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C3a_Mt1 h_B1_C3a_UB h_B1_C3a_WRdt h_B1_C3a_b2 h_B1_C3a_dm h_B1_C3a_dmm h_B1_C3a_dp h_B1_C3a_s h_B1_C3a_t h_B1_C3a_tmS h_B1_C3a_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc_halo := cert_B1_C3a_halo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_C3a_Mt1 h_B1_C3a_UB h_B1_C3a_WRdt h_B1_C3a_b2 h_B1_C3a_dm h_B1_C3a_dmm h_B1_C3a_dp h_B1_C3a_s h_B1_C3a_sMB h_B1_C3a_t h_B1_C3a_vB
            have h1_halo : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [ba_lo, D1_lo]; dsimp only [WRdt] at hc_halo; simp only [natCast_add_eq, natCast_mul_eq] at hc_halo ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1_halo
        · let _a := x0
          let _b := u - 3 * x0 - 3
          let WR := 14 * v + 3 * u + 2 * dt + 16 * e3 + 1 * zp + 40
          let WRdt := WR + 8 * dt3
          obtain ⟨h_rx0_B1_C3b, h_ru_B1_C3b⟩ := reparam_C3b x0 u _a _b hC3a rfl rfl
          have h_WR_x0_B1_C3b : 14 * x0 + 3 * u + 2 * dt + 16 * e3 + 1 * zp + 68 = WR := mk_WR_x0 14 3 2 16 1 40 x0 u dt e3 zp v WR hv_eq rfl
          have h_WRdt_x0_B1_C3b : 14 * x0 + 3 * u + 18 * dt + 16 * e3 + 1 * zp + 92 = WRdt := mk_WRdt_x0 14 3 2 16 1 68 x0 u dt e3 zp WR WRdt dt3 h_WR_x0_B1_C3b rfl hdt3_eq
          have h_B1_C3b_Mt1 : 55 * _a + 12 * _b + 55 * dt + 19 * e3 + 3 * zp + 122 = 17 * Mt1 := subcone_lin_5 19 12 55 19 3 86 55 12 122 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * Mt1) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_Mt1
          have h_B1_C3b_UB : 4 * _a + 1 * _b + 0 * dt + 0 * e3 + 0 * zp + 6 = UB := subcone_lin_5 1 1 0 0 0 3 4 1 6 1 0 3 1 3 x0 u _a _b dt e3 zp (UB) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_UB
          have h_B1_C3b_WR : 23 * _a + 3 * _b + 2 * dt + 16 * e3 + 1 * zp + 77 = WR := subcone_lin_5 14 3 2 16 1 68 23 3 77 1 0 3 1 3 x0 u _a _b dt e3 zp (WR) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_WR_x0_B1_C3b
          have h_B1_C3b_WRdt : 23 * _a + 3 * _b + 18 * dt + 16 * e3 + 1 * zp + 101 = WRdt := subcone_lin_5 14 3 18 16 1 92 23 3 101 1 0 3 1 3 x0 u _a _b dt e3 zp (WRdt) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_WRdt_x0_B1_C3b
          have h_B1_C3b_b2 : 103 * _a + 20 * _b + 86 * dt + 43 * e3 + 5 * zp + 192 = 17 * b2 := subcone_lin_5 43 20 86 43 5 132 103 20 192 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * b2) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_b2
          have h_B1_C3b_dm : 52 * _a + 3 * _b + 86 * dt + 43 * e3 + 5 * zp + 141 = 17 * dm := subcone_lin_5 43 3 86 43 5 132 52 3 141 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * dm) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_dm
          have h_B1_C3b_dmm : 52 * _a + 3 * _b + 86 * dt + 43 * e3 + 5 * zp + 124 = 17 * dmm := subcone_lin_5 43 3 86 43 5 115 52 3 124 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * dmm) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_dmm
          have h_B1_C3b_dp : 52 * _a + 3 * _b + 86 * dt + 43 * e3 + 5 * zp + 158 = 17 * dp := subcone_lin_5 43 3 86 43 5 149 52 3 158 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * dp) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_dp
          have h_B1_C3b_s : 72 * _a + 12 * _b + 55 * dt + 19 * e3 + 3 * zp + 156 = 17 * s := subcone_lin_5 36 12 55 19 3 120 72 12 156 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * s) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_s
          have h_B1_C3b_sMB : 127 * _a + 24 * _b + 110 * dt + 38 * e3 + 6 * zp + 278 = 17 * sMB := subcone_lin_5 55 24 110 38 6 206 127 24 278 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * sMB) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_sMB
          have h_B1_C3b_t : 48 * _a + 8 * _b + 31 * dt + 24 * e3 + 2 * zp + 104 = 17 * t := subcone_lin_5 24 8 31 24 2 80 48 8 104 1 0 3 1 3 x0 u _a _b dt e3 zp (17 * t) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_t
          have h_B1_C3b_tmS : 48 * _a + 8 * _b + 31 * dt + 24 * e3 + 2 * zp + 87 = tmS17 := subcone_lin_5 24 8 31 24 2 63 48 8 87 1 0 3 1 3 x0 u _a _b dt e3 zp (tmS17) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_tmS
          have h_B1_C3b_vB : 1 * _a + 0 * _b + 0 * dt + 0 * e3 + 0 * zp + 2 = v := subcone_lin_5 1 0 0 0 0 2 1 0 2 1 0 3 1 3 x0 u _a _b dt e3 zp (v) h_rx0_B1_C3b h_ru_B1_C3b (by decide) (by decide) (by decide) h_B1_vB
          refine ⟨WR, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hc := cert_B1_C3b_gt _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B1_C3b_WR h_B1_C3b_b2 h_B1_C3b_dmm h_B1_C3b_s h_B1_C3b_sMB h_B1_C3b_t h_B1_C3b_tmS h_B1_C3b_vB
            rw [← htmS17] at hc
            have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t * WR - 4 * v * (6 * t * D1_t - 2 * sMB * S1_t)) := by
              dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 4913 (by decide) 0 _ h1
          · have hc := cert_B1_C3b_glo _a _b dt e3 zp WR (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) v h_B1_C3b_WR h_B1_C3b_b2 h_B1_C3b_dmm h_B1_C3b_s h_B1_C3b_sMB h_B1_C3b_t h_B1_C3b_vB
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((2 * (s : Int)) * s * S1_lo * WR -
                4 * v * (6 * (t * sMB) * D1_lo - 2 * (2 * (s : Int)) * sMB * S1_lo)) := by
              dsimp only [S1_lo, D1_lo]; simp only [natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B1_C3b_hqt _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C3b_Mt1 h_B1_C3b_UB h_B1_C3b_WRdt h_B1_C3b_b2 h_B1_C3b_dm h_B1_C3b_dmm h_B1_C3b_dp h_B1_C3b_s h_B1_C3b_t h_B1_C3b_tmS h_B1_C3b_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (s : Int) * Mt1 * bq_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [bq_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc := cert_B1_C3b_hqlo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_C3b_Mt1 h_B1_C3b_UB h_B1_C3b_WRdt h_B1_C3b_b2 h_B1_C3b_dm h_B1_C3b_dmm h_B1_C3b_dp h_B1_C3b_s h_B1_C3b_sMB h_B1_C3b_t h_B1_C3b_vB
            have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (s : Int) * Mt1 * bq_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [bq_lo, D1_lo]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1
          · have hc := cert_B1_C3b_hat _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) tmS17 v h_B1_C3b_Mt1 h_B1_C3b_UB h_B1_C3b_WRdt h_B1_C3b_b2 h_B1_C3b_dm h_B1_C3b_dmm h_B1_C3b_dp h_B1_C3b_s h_B1_C3b_t h_B1_C3b_tmS h_B1_C3b_vB
            rw [← htmS17] at hc
            have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (Mt1 : Int) * ba_t - UB * v * (WR + 8 * dt3) * D1_t) := by
              dsimp only [ba_t, D1_t]; dsimp only [WRdt] at hc; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
            exact int_unscale 1419857 (by decide) 0 _ h1
          · have hc_halo := cert_B1_C3b_halo _a _b dt e3 zp (17 * Mt1) UB WRdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_C3b_Mt1 h_B1_C3b_UB h_B1_C3b_WRdt h_B1_C3b_b2 h_B1_C3b_dm h_B1_C3b_dmm h_B1_C3b_dp h_B1_C3b_s h_B1_C3b_sMB h_B1_C3b_t h_B1_C3b_vB
            have h1_halo : (24137569 : Int) * 0 ≤ 24137569 * (48 * (Mt1 : Int) * ba_lo - UB * v * (WR + 8 * dt3) * D1_lo) := by
              dsimp only [ba_lo, D1_lo]; dsimp only [WRdt] at hc_halo; simp only [natCast_add_eq, natCast_mul_eq] at hc_halo ⊢; grind
            exact int_unscale 24137569 (by decide) 0 _ h1_halo
  rcases hsubcone with ⟨W_sub, hgt_s, hglo_s, hhqt_s, hhqlo_s, hhat_s, hhalo_s⟩
  have hs_nn : (0 : Int) ≤ s := Int.natCast_nonneg s
  have hs_pos_nat : 0 < s := by rw [hs_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hhat_mul : 0 ≤ 48 * (s : Int) * Mt1 * ba_t - s * UB * v * (W_sub + 8 * dt3) * D1_t := by
    have := Int.mul_le_mul_of_nonneg_left hhat_s hs_nn; grind
  have hhalo_mul : 0 ≤ 48 * (s : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * sMB) - (4 * s * b2 * dm - 4 * b2 * v * dm) * (2 * s)) -
      s * UB * v * (W_sub + 8 * dt3) * (4 * b2 * (t * sMB) - 4 * b2 * (2 * s)) := by
    have := Int.mul_le_mul_of_nonneg_left hhalo_s hs_nn; grind
  obtain ⟨hwj, hSp, hDS, hmx, hif⟩ := case3_43_4_regimeB_eps1_from_ep
    t s w dm dt j r' s' α b2 dp dmm v Mt1 UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap
    hj2 hjt hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hb2_pos hdm_pos hMt1_pos hdt_lt hU_ub hdp_eq hdmm_eq
    hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt
    (t * sMB) (2 * s) (Nat.mul_pos (by decide) hs_pos_nat) (by rw [Nat.mul_comm j (2 * s)]; exact hjlo) s sMB hs_pos_nat hsMB_2s' hαs_le W_sub
    hD1_lo hS1_lo hwj_lo hbq_lo hba_lo htail_lo hgt_s hglo_s hhqt_s hhqlo_s hhat_mul hhalo_mul
  exact ⟨hD_pos, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmx, hwj, hSp, hDS, hmx, hif⟩

theorem case3_43_4_regimeB_eps1_BrL
    (dt e3 t s w dm j r' s' α b2 dp dmm x0 u v zp Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hU_ub : U_gap = UB)
    (h_B1_t : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 80 = 17 * t)
    (h_B1_s : 36 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 120 = 17 * s)
    (h_B1_dm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * dm)
    (h_B1_w : 86 * x0 + 23 * u + 172 * dt + 86 * e3 + 10 * zp + 281 = 17 * w)
    (h_B1_Mt1 : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 86 = 17 * Mt1)
    (h_B1_Y : 19 * x0 + 12 * u + 55 * dt + 19 * e3 + 3 * zp + 103 = 17 * Y)
    (h_B1_sMB : 55 * x0 + 24 * u + 110 * dt + 38 * e3 + 6 * zp + 206 = 17 * sMB)
    (h_B1_vB : 1 * x0 + 0 * u + 0 * dt + 0 * e3 + 0 * zp + 2 = v)
    (h_B1_UB : 1 * x0 + 1 * u + 0 * dt + 0 * e3 + 0 * zp + 3 = UB)
    (h_B1_tmS : 24 * x0 + 8 * u + 31 * dt + 24 * e3 + 2 * zp + 63 = tmS17)
    (h_B1_WL : 5 * x0 + 3 * u + 2 * dt + 10 * e3 + 1 * zp + 10 = WL)
    (h_B1_WLdt : 5 * x0 + 3 * u + 18 * dt + 10 * e3 + 1 * zp + 34 = WLdt)
    (h_B1_linL : 30 * x0 + 56 * u + 200 * dt + 100 * e3 + 10 * zp + 160 = linL)
    (h_B1_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * b2)
    (h_B1_dp : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * dp)
    (h_B1_dmm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 115 = 17 * dmm)
    (hts' : t * s' ≤ s * j) (hj2 : 2 ≤ j) (hjt : j ≤ t) (ht2 : 2 ≤ t)
    (hα_pos : 1 ≤ α) (hα_le_v : α ≤ v) (hs'pos : 0 < s') (hUB_pos : 0 < UB)
    (hs_add : s = Mt1 + v) (hs'_add : s' = Mt1 + α) (hsMB_eq : sMB = s + Mt1) (hY_eq : Y = Mt1 + 1)
    (hb2_pos : 1 ≤ b2) (hdm_pos : 1 ≤ dm) (hMt1_pos : 1 ≤ Mt1) (hdt_lt : 2 * dt < dt3)
    (htmS17 : 17 * (t - 1) = tmS17) (hWLdt_eq : WLdt = WL + 8 * dt3)
    (hdp_eq : dp = dm + 1) (hdmm_eq : dmm + 1 = dm)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dmm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dp + dmm * dmm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm) (hα_eq : α + 1 = r')
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hD_pos : 0 < D)
    (hD1t_pos : (1 : Int) ≤ 4 * b2 * t - 4 * b2)
    (hS1t_pos : (1 : Int) ≤ 4 * dmm * t - 4 * b2)
    (hbqt_pos : (1 : Int) ≤ ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v))
    (hbat_pos : (1 : Int) ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm))
    (htailt : 0 ≤ (s : Int) * (4 * dmm * t - 4 * b2) - (4 * b2 * t - 4 * b2) * v)
    (hBrL : ¬(v ≤ 2 * α)) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dmm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have h2α_le : 2 * α ≤ v := Nat.le_of_lt (Nat.lt_of_not_ge hBrL)
  have hY_le_s' : Y ≤ s' := by rw [hY_eq, hs'_add]; exact Nat.add_le_add_left hα_pos Mt1
  have hjlo : t * Y ≤ s * j := Nat.le_trans (Nat.mul_le_mul_left t hY_le_s') hts'
  have hαsMB_le : α * sMB ≤ v * s' := by
    have hs'_c : (s' : Int) = Mt1 + α := by rw [hs'_add]; simp only [natCast_add_eq]
    have hs_c : (s : Int) = Mt1 + v := by rw [hs_add]; simp only [natCast_add_eq]
    have hsMB_c : (sMB : Int) = s + Mt1 := by rw [hsMB_eq]; simp only [natCast_add_eq]
    have hid : (v : Int) * s' - α * sMB = Mt1 * (v - 2 * α) := by grind
    have hnn : (0 : Int) ≤ Mt1 * ((v : Int) - 2 * α) := Int.mul_nonneg (Int.natCast_nonneg Mt1) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr h2α_le))
    omega
  have h2Mt1_2s' : 2 * Mt1 ≤ 2 * s' := by
    rw [hs'_add]; exact Nat.mul_le_mul_left 2 (Nat.le_add_right Mt1 α)
  have hD1_lo : (1 : Int) ≤ 4 * b2 * (t * Y) - 4 * b2 * s := by
    have hc := cert_B1_BrL_D1 x0 u dt e3 zp (17 * Y) (17 * b2) (17 * s) (17 * t) h_B1_Y h_B1_b2 h_B1_s h_B1_t
    have h1 : (0 : Int) < 4913 * (4 * (b2 : Int) * (t * Y) - 4 * b2 * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hS1_lo : (1 : Int) ≤ 4 * dmm * (t * Y) - 4 * b2 * s := by
    have hc := cert_B1_BrL_S1 x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dmm) (17 * s) (17 * t) h_B1_Y h_B1_b2 h_B1_dmm h_B1_s h_B1_t
    have h1 : (0 : Int) < 4913 * (4 * (dmm : Int) * (t * Y) - 4 * b2 * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 _ h1
  have hwj_lo : (w : Int) * s ≤ (t * Y) * dm := by
    have hc := cert_B1_BrL_wj x0 u dt e3 zp (17 * Y) (17 * dm) (17 * s) (17 * t) (17 * w) h_B1_Y h_B1_dm h_B1_s h_B1_t h_B1_w
    have h1 : (4913 : Int) * ((w : Int) * s) ≤ 4913 * ((t * Y : Int) * dm) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 4913 (by decide) _ _ h1
  have hbq_lo : (1 : Int) ≤ ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s := by
    have hc := cert_B1_BrL_bqlo x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) v h_B1_Y h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_s h_B1_t h_B1_vB
    have h1 : (0 : Int) < 83521 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 _ h1
  have hba_lo : (1 : Int) ≤ ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s := by
    have hc := cert_B1_BrL_balo x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) v h_B1_Y h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_s h_B1_t h_B1_vB
    have h1 : (0 : Int) < 1419857 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 1419857 (by decide) 0 _ h1
  have htail_lo : 0 ≤ (s : Int) * (4 * dmm * (t * Y) - 4 * b2 * s) - (4 * b2 * (t * Y) - 4 * b2 * s) * v := by
    have hc := cert_B1_BrL_taillo x0 u dt e3 zp (17 * Y) (17 * b2) (17 * dmm) (17 * s) (17 * t) v h_B1_Y h_B1_b2 h_B1_dmm h_B1_s h_B1_t h_B1_vB
    have h1 : (83521 : Int) * 0 ≤ 83521 * ((s : Int) * (4 * dmm * (t * Y) - 4 * b2 * s) - (4 * b2 * (t * Y) - 4 * b2 * s) * v) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 83521 (by decide) 0 _ h1
  have hgt : 0 ≤ (sMB : Int) * S1_t * WL - 4 * v * (6 * t * D1_t - 2 * (2 * Mt1) * S1_t) := by
    have hc := cert_B1_BrL_gt x0 u dt e3 zp (17 * Mt1) WL (17 * b2) (17 * dmm) (17 * sMB) (17 * t) tmS17 v h_B1_Mt1 h_B1_WL h_B1_b2 h_B1_dmm h_B1_sMB h_B1_t h_B1_tmS h_B1_vB
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((sMB : Int) * S1_t * WL - 4 * v * (6 * t * D1_t - 2 * (2 * Mt1) * S1_t)) := by
      dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 4913 (by decide) 0 _ h1
  have hglo : 0 ≤ (s : Int) * sMB * (4 * dmm * (t * Y) - 4 * b2 * s) * WL -
      4 * v * (6 * (t * Y) * (4 * b2 * (t * Y) - 4 * b2 * s) - 2 * s * (2 * Mt1) * (4 * dmm * (t * Y) - 4 * b2 * s)) := by
    have hc := cert_B1_BrL_glo x0 u dt e3 zp (17 * Mt1) WL (17 * Y) (17 * b2) (17 * dmm) (17 * s) (17 * sMB) (17 * t) v h_B1_Mt1 h_B1_WL h_B1_Y h_B1_b2 h_B1_dmm h_B1_s h_B1_sMB h_B1_t h_B1_vB
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * ((s : Int) * sMB * (4 * dmm * (t * Y) - 4 * b2 * s) * WL -
        4 * v * (6 * (t * Y) * (4 * b2 * (t * Y) - 4 * b2 * s) - 2 * s * (2 * Mt1) * (4 * dmm * (t * Y) - 4 * b2 * s))) := by
      simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqt : 0 ≤ 48 * (sMB : Int) * Mt1 * bq_t - UB * v * (WL + 8 * dt3) * D1_t := by
    have hc := cert_B1_BrL_hqt x0 u dt e3 zp (17 * Mt1) UB WLdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * sMB) (17 * t) tmS17 v h_B1_Mt1 h_B1_UB h_B1_WLdt h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_sMB h_B1_t h_B1_tmS h_B1_vB
    rw [← htmS17, hWLdt_eq] at hc
    have h1 : (1419857 : Int) * 0 ≤ 1419857 * (48 * (sMB : Int) * Mt1 * bq_t - UB * v * (WL + 8 * dt3) * D1_t) := by
      dsimp only [bq_t, D1_t]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 1419857 (by decide) 0 _ h1
  have hhqlo : 0 ≤ 48 * (sMB : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s) -
      UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s) := by
    have hc := cert_B1_BrL_hqlo x0 u dt e3 zp (17 * Mt1) UB WLdt (17 * Y) (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) v h_B1_Mt1 h_B1_UB h_B1_WLdt h_B1_Y h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_s h_B1_sMB h_B1_t h_B1_vB
    rw [hWLdt_eq] at hc
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (sMB : Int) * Mt1 * (((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * (t * Y) - (4 * b2 * dm - 4 * b2 * v) * s) -
        UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s)) := by
      simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  have hhat : 0 ≤ 48 * (sMB : Int) * Mt1 * ba_t - s * UB * v * (WL + 8 * dt3) * D1_t := by
    have hc := cert_B1_BrL_hat x0 u dt e3 zp (17 * Mt1) UB WLdt (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * sMB) (17 * t) tmS17 v h_B1_Mt1 h_B1_UB h_B1_WLdt h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_s h_B1_sMB h_B1_t h_B1_tmS h_B1_vB
    rw [← htmS17, hWLdt_eq] at hc
    have h1 : (24137569 : Int) * 0 ≤ 24137569 * (48 * (sMB : Int) * Mt1 * ba_t - s * UB * v * (WL + 8 * dt3) * D1_t) := by
      dsimp only [ba_t, D1_t]; simp only [natCast_add_eq, natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 24137569 (by decide) 0 _ h1
  have hhalo : 0 ≤ 48 * (sMB : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s) -
      s * UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s) := by
    have hc_b2 := cert_B1_BrL_b2b x0 u dt e3 zp UB WLdt linL (17 * sMB) h_B1_UB h_B1_WLdt h_B1_linL h_B1_sMB
    have hc_b1 := cert_B1_BrL_b1alo x0 u dt e3 zp (17 * Mt1) (17 * Y) (17 * b2) (17 * dm) (17 * dmm) (17 * dp) linL (17 * s) (17 * t) v h_B1_Mt1 h_B1_Y h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_linL h_B1_s h_B1_t h_B1_vB
    have h_b2 : 17 * (UB : Int) * (WL + 8 * dt3) ≤ (sMB : Int) * linL := by
      rw [hWLdt_eq] at hc_b2
      have h1 : (17 : Int) * (17 * (UB : Int) * (WL + 8 * dt3)) ≤ 17 * ((sMB : Int) * linL) := by
        simp only [natCast_add_eq, natCast_mul_eq] at hc_b2 ⊢; grind
      exact int_unscale 17 (by decide) _ _ h1
    have h_b1 : (4 * b2 * (t * Y) - 4 * b2 * s : Int) * (s : Int) * v * linL ≤
        17 * (48 * (Mt1 : Int) * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s)) := by
      have h1 : (1419857 : Int) * ((4 * b2 * (t * Y) - 4 * b2 * s : Int) * s * v * linL) ≤
          1419857 * (17 * (48 * (Mt1 : Int) * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s))) := by
        simp only [natCast_mul_eq] at hc_b1 ⊢; grind
      exact int_unscale 1419857 (by decide) _ _ h1
    have hmul_sMB := Int.mul_le_mul_of_nonneg_left h_b1 (Int.natCast_nonneg sMB)
    have hcoef : (0 : Int) ≤ (4 * b2 * (t * Y) - 4 * b2 * s) * s * v :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_trans (by decide) hD1_lo) (Int.natCast_nonneg s)) (Int.natCast_nonneg v)
    have hmul_rest := Int.mul_le_mul_of_nonneg_left h_b2 hcoef
    have hcomb : (17 : Int) * ((s : Int) * UB * v * (WL + 8 * dt3) * (4 * b2 * (t * Y) - 4 * b2 * s)) ≤
        17 * (48 * (sMB : Int) * Mt1 * (((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * (t * Y) - (4 * s * b2 * dm - 4 * b2 * v * dm) * s)) := by
      have := hmul_rest; have := hmul_sMB; grind
    exact Int.sub_nonneg.mpr (int_unscale 17 (by decide) _ _ hcomb)
  have hs_pos : 0 < s := by rw [hs_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le hα_pos hα_le_v)
  have hsMB_pos : 0 < sMB := by rw [hsMB_eq]; exact Nat.add_pos_right s hMt1_pos
  have ⟨hwj, hSp, hDS, hmx, hif⟩ := case3_43_4_regimeB_eps1_from_ep
    t s w dm dt j r' s' α b2 dp dmm v Mt1 UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap
    hj2 hjt hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hb2_pos hdm_pos hMt1_pos hdt_lt hU_ub hdp_eq hdmm_eq
    hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt
    (t * Y) s hs_pos (by rw [Nat.mul_comm j s]; exact hjlo) sMB (2 * Mt1) hsMB_pos h2Mt1_2s' hαsMB_le WL
    hD1_lo hS1_lo hwj_lo hbq_lo hba_lo htail_lo hgt hglo hhqt hhqlo hhat hhalo
  exact ⟨hD_pos, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.le_max_left Q0 Qa)) hmx, hwj, hSp, hDS, hmx, hif⟩

theorem case3_43_4_regimeB_eps1_core
    (k p dt e3 t s ℓ M w dm r st j r' s' α b2 dp dmm x0 u v zp Mt Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (_h3M : ¬(3 * M ≤ p))
    (hr : r = ℓ - M) (_hMℓ : M < ℓ) (_hst : st < r) (hts' : t * s' ≤ s * j)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) (_hr3 : 3 ≤ r) (hr'2 : 2 ≤ r')
    (hdm_pos : 1 ≤ dm) (_htM : t < M) (_hrs : r < s)
    (hr'_eq : r' + st = r) (hs'_eq : s' + st = s) (hα_eq : α + 1 = r')
    (hx0_eq : x0 + 3 = r) (hu_eq : p + 1 + u = 3 * M) (hv_eq : v = x0 + 2)
    (hzp : 4 * p = 43 * k + zp)
    (hb2_eq : b2 + 1 = M)
    (hdp_eq : dp = dm + 1) (hdmm_eq : dmm + 1 = dm) (_heps_sub : 1 ≤ dm)
    (hMt_eq : t + Mt = M) (hMt1_eq : Mt1 = Mt + 1) (hY_eq : Y = Mt1 + 1)
    (hsMB_eq : sMB = s + Mt1) (hUB_eq : UB = x0 + u + 3) (hdt3_eq : dt3 = 2 * dt + 3)
    (hWL_eq : WL = 5 * v + 3 * u + 2 * dt + 10 * e3 + zp) (hWLdt_eq : WLdt = WL + 8 * dt3)
    (hlinL_eq : linL = 100 + 30 * v + 56 * u + 200 * dt + 100 * e3 + 10 * zp)
    (htmS17 : 17 * (t - 1) = tmS17)
    (hD_eq : D = 4 * b2 * j * (j - 1))
    (hS_eq : S_num = 4 * s' * (j * dmm - b2))
    (hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dp + dmm * dmm) - 4 * b2 * j * dm))
    (hQ0_eq : Q0 = s' * (r' - 1)) (hQa_eq : Qa = α * dm)
    (hB0_eq : B0_num = lhs0_num - max Q0 Qa * D) (hU_eq : U_gap = ℓ - 1 - dm) :
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * Mt1 * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * Mt1 * B0_num) := by
  obtain ⟨h17k, h_B1_t, h_B1_s, h_B1_dm, h_B1_w, h_B1_Mt1, h_B1_Y, h_B1_sMB,
      h_B1_tmS, h_B1_M⟩ :=
    case3_43_4_regimeB_r3_lin1 k p dt e3 t s ℓ M w dm r x0 u zp Mt Mt1 Y sMB tmS17
      hp ht hs hℓ hw hdm hr hx0_eq hu_eq hzp hMt_eq hMt1_eq hY_eq hsMB_eq htmS17 ht2
  obtain ⟨hU_ub, h_B1_vB, h_B1_UB, h_B1_dt3, h_B1_WL, h_B1_WLdt, h_B1_linL⟩ :=
    case3_43_4_regimeB_r3_lin2 p x0 u dt e3 zp v UB dt3 WL WLdt linL ℓ M dm U_gap
      hdm hdm_pos hU_eq (by rw [← hr]; exact hx0_eq) hu_eq hv_eq hUB_eq hdt3_eq hWL_eq hWLdt_eq hlinL_eq h2M (by rw [← hr]; exact _hr3)
  have hα_pos : 1 ≤ α := by rw [← hα_eq] at hr'2; exact Nat.le_of_add_le_add_right (show 1 + 1 ≤ α + 1 from hr'2)
  have hα_le_v : α ≤ v := by
    have : r' ≤ r := by rw [← hr'_eq]; exact Nat.le_add_right r' st
    clear h17k h_B1_t h_B1_s h_B1_dm h_B1_w h_B1_Mt1 h_B1_Y h_B1_sMB h_B1_tmS h_B1_M h_B1_vB h_B1_UB h_B1_dt3 h_B1_WL h_B1_WLdt h_B1_linL
    omega
  have hs'_add : s' = Mt1 + α := by clear h17k h_B1_t h_B1_s h_B1_dm h_B1_w h_B1_Mt1 h_B1_Y h_B1_sMB h_B1_tmS h_B1_M h_B1_vB h_B1_UB h_B1_dt3 h_B1_WL h_B1_WLdt h_B1_linL; omega
  have hs_add : s = Mt1 + v := by clear h17k h_B1_t h_B1_s h_B1_dm h_B1_w h_B1_Mt1 h_B1_Y h_B1_sMB h_B1_tmS h_B1_M h_B1_vB h_B1_UB h_B1_dt3 h_B1_WL h_B1_WLdt h_B1_linL; omega
  have hs'pos : 0 < s' := by rw [hs'_add]; exact Nat.add_pos_right Mt1 (Nat.lt_of_lt_of_le (by decide) hα_pos)
  have hUB_pos : 0 < UB := by rw [hUB_eq]; exact Nat.add_pos_right _ (by decide)
  have hMt1_pos : 1 ≤ Mt1 := by rw [hMt1_eq]; exact Nat.le_add_left 1 Mt
  have hdt_lt : 2 * dt < dt3 := by rw [hdt3_eq]; exact Nat.lt_add_of_pos_right (by decide)
  have h_B1_b2 : 43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp + 132 = 17 * b2 :=
    lin_b2_of_M (43 * x0 + 20 * u + 86 * dt + 43 * e3 + 5 * zp) 149 M b2 1 h_B1_M hb2_eq (by decide)
  have h_B1_dp : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 149 = 17 * dp :=
    lin_dp_of_dm (43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp) 132 dm dp 1 h_B1_dm hdp_eq
  have h_B1_dmm : 43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp + 115 = 17 * dmm :=
    lin_dmm_of_dm (43 * x0 + 3 * u + 86 * dt + 43 * e3 + 5 * zp) 132 dm dmm 1 h_B1_dm hdmm_eq (by decide)
  have hb2_pos : 1 ≤ b2 := nat_pos_of_int_lt_17 b2 (cert_B1_b2pos x0 u dt e3 zp (17 * b2) h_B1_b2)
  have hdmm_pos : 1 ≤ dmm := nat_pos_of_int_lt_17 dmm (cert_B1_dm_eps x0 u dt e3 zp (17 * dmm) h_B1_dmm)
  have hD_pos : 0 < D := by rw [hD_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb2_pos) (Nat.lt_of_lt_of_le (by decide) hj2)) (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hj2))
  let D1_t : Int := 4 * b2 * t - 4 * b2
  let S1_t : Int := 4 * dmm * t - 4 * b2
  let bq_t : Int := ((b2 : Int) * dp + dmm * dmm - 4 * b2 * v) * t - (4 * b2 * dm - 4 * b2 * v)
  let ba_t : Int := ((s : Int) * (b2 * dp + dmm * dmm) - 4 * b2 * v * dm) * t - (4 * s * b2 * dm - 4 * b2 * v * dm)
  have hD1t_pos : (1 : Int) ≤ D1_t := by
    have hc := cert_B1_D1t x0 u dt e3 zp (17 * b2) tmS17 h_B1_b2 h_B1_tmS
    rw [← htmS17] at hc
    have h1 : (0 : Int) < 289 * D1_t := by
      dsimp only [D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_lt_unscale 289 (by decide) 0 D1_t h1
  have hS1t_pos : (1 : Int) ≤ S1_t := by
    have hc := cert_B1_S1t x0 u dt e3 zp (17 * b2) (17 * dmm) (17 * t) h_B1_b2 h_B1_dmm h_B1_t
    have h1 : (0 : Int) < 289 * S1_t := by dsimp only [S1_t]; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 289 (by decide) 0 S1_t h1
  have hbqt_pos : (1 : Int) ≤ bq_t := by
    have hc := cert_B1_bqt x0 u dt e3 zp (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * t) v h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_t h_B1_vB
    have h1 : (0 : Int) < 4913 * bq_t := by dsimp only [bq_t]; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 4913 (by decide) 0 bq_t h1
  have hbat_pos : (1 : Int) ≤ ba_t := by
    have hc := cert_B1_bat x0 u dt e3 zp (17 * b2) (17 * dm) (17 * dmm) (17 * dp) (17 * s) (17 * t) v h_B1_b2 h_B1_dm h_B1_dmm h_B1_dp h_B1_s h_B1_t h_B1_vB
    have h1 : (0 : Int) < 83521 * ba_t := by dsimp only [ba_t]; simp only [natCast_mul_eq] at hc ⊢; grind
    exact int_lt_unscale 83521 (by decide) 0 ba_t h1
  have htailt : 0 ≤ (s : Int) * S1_t - D1_t * v := by
    have hc := cert_B1_tailt x0 u dt e3 zp (17 * b2) (17 * dmm) (17 * s) (17 * t) tmS17 v h_B1_b2 h_B1_dmm h_B1_s h_B1_t h_B1_tmS h_B1_vB
    rw [← htmS17] at hc
    have h1 : (4913 : Int) * 0 ≤ 4913 * ((s : Int) * S1_t - D1_t * v) := by
      dsimp only [S1_t, D1_t]; simp only [natCast_mul_eq] at hc ⊢; rw [Int.ofNat_sub (Nat.le_trans (by decide : 1 ≤ 2) ht2)] at hc; grind
    exact int_unscale 4913 (by decide) 0 _ h1
  by_cases hBrR : v ≤ 2 * α
  · exact case3_43_4_regimeB_eps1_BrR
      k dt e3 t s w dm j r' s' α b2 dp dmm x0 u v zp Mt Mt1 sMB UB dt3 D S_num lhs0_num Q0 Qa B0_num U_gap tmS17
      h17k hU_ub h_B1_t h_B1_s h_B1_dm h_B1_w h_B1_Mt1 h_B1_sMB h_B1_vB h_B1_UB h_B1_dt3 h_B1_tmS h_B1_b2 h_B1_dp h_B1_dmm
      hts' hj2 hjt ht2 hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hsMB_eq hb2_pos hdm_pos hMt1_pos hdt_lt htmS17 hdt3_eq hv_eq hdp_eq hdmm_eq
      hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt hBrR
  · exact case3_43_4_regimeB_eps1_BrL
      dt e3 t s w dm j r' s' α b2 dp dmm x0 u v zp Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap
      hU_ub h_B1_t h_B1_s h_B1_dm h_B1_w h_B1_Mt1 h_B1_Y h_B1_sMB h_B1_vB h_B1_UB h_B1_tmS h_B1_WL h_B1_WLdt h_B1_linL h_B1_b2 h_B1_dp h_B1_dmm
      hts' hj2 hjt ht2 hα_pos hα_le_v hs'pos hUB_pos hs_add hs'_add hsMB_eq hY_eq hb2_pos hdm_pos hMt1_pos hdt_lt htmS17 hWLdt_eq hdp_eq hdmm_eq
      hD_eq hS_eq hlhs0_eq hQ0_eq hQa_eq hα_eq hB0_eq hD_pos hD1t_pos hS1t_pos hbqt_pos hbat_pos htailt hBrR

theorem case3_43_4_regimeB_eps1
    (k p dt e3 t s ℓ M w dm r st j : Nat)
    (hp : 43 * k ≤ 4 * p) (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s) (h2M : p - ℓ < 2 * M)
    (hw : w = p - M) (hdm : dm = p - 2 * M) (h3M : ¬(3 * M ≤ p))
    (hr : r = ℓ - M) (hMℓ : M < ℓ) (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) (hr3 : 3 ≤ r) (hr'2 : 2 ≤ r - st)
    (hdm_pos : 1 ≤ dm) (htM : t < M) (hrs : r < s) (heps_eq : dm % 2 = 1) :
    let r' := r - st
    let s' := s - st
    let m0 := (dm + 1) / 2
    let eps := 2 * m0 - dm
    let b2 := M - eps
    let D := 4 * b2 * j * (j - 1)
    let S_num := 4 * s' * (j * (dm - eps) - b2)
    let lhs0_num := s' * (j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * j * dm)
    let Q0 := s' * (r' - 1)
    let α := r' - 1
    let Qa := α * dm
    let B0_num := lhs0_num - max Q0 Qa * D
    let U_gap := ℓ - 1 - dm
    0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
    0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧
    (if 2 * S_num < 3 * D
     then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * (M - t + 1) * B0_num
     else U_gap * D * D * dt * α < 2 * S_num * (M - t + 1) * B0_num) := by
  intro r' s' m0 eps b2 D S_num lhs0_num Q0 α Qa B0_num U_gap
  have heps_v : eps = 1 := by dsimp only [m0, eps]; omega
  let x0 := r - 3
  let u := 3 * M - p - 1
  let v := x0 + 2
  have hx0_eq : x0 + 3 = r := by dsimp only [x0]; omega
  have hu_eq : p + 1 + u = 3 * M := by dsimp only [u]; omega
  let zp := 4 * p - 43 * k
  have hzp : 4 * p = 43 * k + zp := by omega
  let Mt := M - t
  let Mt1 := M - t + 1
  let Y := Mt1 + 1
  let sMB := s + Mt1
  let UB := x0 + u + 3
  let dt3 := 2 * dt + 3
  let WL := 5 * v + 3 * u + 2 * dt + 10 * e3 + zp
  let WLdt := WL + 8 * dt3
  let linL := 100 + 30 * v + 56 * u + 200 * dt + 100 * e3 + 10 * zp
  let tmS17 := 17 * (t - 1)
  have hr'_eq : r' + st = r := by dsimp only [r']; omega
  have hs'_eq : s' + st = s := by dsimp only [s']; omega
  have hα_eq : α + 1 = r' := by dsimp only [α]; omega
  have hMt_eq : t + Mt = M := by dsimp only [Mt]; omega
  have hb2_eq : b2 + 1 = M := by dsimp only [b2]; rw [heps_v]; omega
  have hts' : t * s' ≤ s * j := by
    have h1 : s * t ≤ s * j + t * st := by
      have hsub : s * (t - j) + s * j = s * t := by rw [← Nat.mul_add, Nat.sub_add_cancel hjt]
      omega
    have h2 : t * s' + t * st = t * s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : st ≤ s)]
    have hts_c : t * s = s * t := Nat.mul_comm t s
    omega
  let dp := dm + eps
  let dmm := dm - eps
  have heps_sub : 1 ≤ dm := by omega
  have hdp_eq : dp = dm + 1 := by dsimp only [dp]; rw [heps_v]
  have hdmm_eq : dmm + 1 = dm := by dsimp only [dmm]; rw [heps_v]; omega
  have hS_eq : S_num = 4 * s' * (j * dmm - b2) := rfl
  have hlhs0_eq : lhs0_num = s' * (j * j * (b2 * dp + dmm * dmm) - 4 * b2 * j * dm) := rfl
  exact case3_43_4_regimeB_eps1_core
    k p dt e3 t s ℓ M w dm r st j r' s' α b2 dp dmm x0 u v zp Mt Mt1 Y sMB UB dt3 WL WLdt linL tmS17 D S_num lhs0_num Q0 Qa B0_num U_gap
    hp ht ht2 hs hℓ h2M hw hdm h3M hr hMℓ hst hts' hj2 hjt hr3 hr'2 hdm_pos htM hrs
    hr'_eq hs'_eq hα_eq hx0_eq hu_eq rfl hzp hb2_eq hdp_eq hdmm_eq heps_sub
    hMt_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hS_eq hlhs0_eq rfl rfl rfl rfl


theorem case3_43_4_regimeB
    (k p dt e3 t s ℓ M w dm d0 r st j : Nat)
    (_hk : 1 ≤ k) (hp : 43 * k ≤ 4 * p)
    (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hMℓ : M < ℓ)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (h3M : ¬(3 * M ≤ p)) (hd0_eq : d0 = 0)
    (hr : r = ℓ - M) (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t)
    (hd0_lt_r' : d0 < r - st) :
    let r' := r - st
    let s' := s - st
    let m0 := (dm + 1) / 2
    let eps := 2 * m0 - dm
    let b2 := M - eps
    let D := 4 * b2 * j * (j - 1)
    let S_num := 4 * s' * (j * (dm - eps) - b2)
    let lhs0_num := s' * (j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * j * dm)
    let Q0 := s' * (r' - 1)
    let α := r' - 1 - d0
    let β := (M - t + 1 + d0) * d0
    let Qa := α * dm + β
    let B0_num := lhs0_num - max Q0 Qa * D
    let U_gap := ℓ - 1 - dm
    (2 ≤ r' → 0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm) ∧
    (d0 + 2 ≤ r' → 0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧ w ≤ j * dm ∧
      (if 2 * S_num < 3 * D
       then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * (M - t + 1) * B0_num
       else U_gap * D * D * dt * α < 2 * S_num * (M - t + 1) * B0_num)) := by
  intro r' s' m0 eps b2 D S_num lhs0_num Q0 α β Qa B0_num U_gap
  have hdm_pos : 1 ≤ dm := by omega
  have htM : t < M := by omega
  have hrs : r < s := by omega
  by_cases hr'2 : 2 ≤ r'
  · have hd02 : d0 + 2 ≤ r' := by omega
    have hα_simp : α = r' - 1 := by dsimp only [α]; rw [hd0_eq, Nat.sub_zero]
    have hβ_simp : β = 0 := by dsimp only [β]; rw [hd0_eq, Nat.mul_zero]
    have hQa_simp : Qa = (r' - 1) * dm := by dsimp only [Qa]; rw [hα_simp, hβ_simp, Nat.add_zero]
    have hs_num_simp : S_num = 4 * s' * (j * (dm - eps) - b2) := rfl
    have hcore : 0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm ∧
        0 < S_num ∧ D * (r' - 1) ≤ S_num * j ∧ max Q0 ((r' - 1) * dm) * D < lhs0_num ∧
        (if 2 * S_num < 3 * D
         then U_gap * ((6 * D * D - 4 * D * S_num) * (r' - 1) * (r' - 1) + 4 * D * S_num * (r' - 1) * dt) < 12 * S_num * (M - t + 1) * (lhs0_num - max Q0 ((r' - 1) * dm) * D)
         else U_gap * D * D * dt * (r' - 1) < 2 * S_num * (M - t + 1) * (lhs0_num - max Q0 ((r' - 1) * dm) * D)) := by
      by_cases hr2 : r = 2
      · have hst0 : st = 0 := by dsimp only [r'] at hr'2; omega
        have hj_eq : j = t := by
          rw [hst0, Nat.mul_zero] at h_tst
          have : t - j = 0 := by
            by_cases h0 : t - j = 0
            · exact h0
            · exfalso
              have h1 : 1 ≤ t - j := by omega
              have h2 := Nat.mul_le_mul_left s h1
              omega
          omega
        have hr'eq : r' = 2 := by dsimp only [r']; omega
        have hs'eq : s' = s := by dsimp only [s']; omega
        have hℓM : ℓ = 2 + M := by omega
        let u := 3 * M - p - 1
        have hu : p + 1 + u = 3 * M := by dsimp only [u]; omega
        by_cases heps : dm % 2 = 0
        · have hR := case3_43_4_regimeB_r2_eps0 k p dt e3 t s ℓ M w dm u hp ht ht2 hs hℓ h2M hw hdm hu hℓM htM hdm_pos heps
          dsimp only [D, S_num, lhs0_num, Q0, B0_num, U_gap, b2, eps, m0] at *
          simpa [hj_eq, hst0, hr'eq, hs'eq, hQa_simp] using hR
        · have heps1 : dm % 2 = 1 := by omega
          have hR := case3_43_4_regimeB_r2_eps1 k p dt e3 t s ℓ M w dm u hp ht ht2 hs hℓ h2M hw hdm hu hℓM htM hdm_pos heps1
          dsimp only [D, S_num, lhs0_num, Q0, B0_num, U_gap, b2, eps, m0] at *
          simpa [hj_eq, hst0, hr'eq, hs'eq, hQa_simp] using hR
      · have hr3 : 3 ≤ r := by dsimp only [r'] at hr'2; omega
        by_cases heps : dm % 2 = 0
        · exact case3_43_4_regimeB_eps0 k p dt e3 t s ℓ M w dm r st j hp ht ht2 hs hℓ h2M hw hdm h3M hr hMℓ hst h_tst hj2 hjt hr3 hr'2 hdm_pos htM hrs heps
        · have heps1 : dm % 2 = 1 := by omega
          exact case3_43_4_regimeB_eps1 k p dt e3 t s ℓ M w dm r st j hp ht ht2 hs hℓ h2M hw hdm h3M hr hMℓ hst h_tst hj2 hjt hr3 hr'2 hdm_pos htM hrs heps1
    rcases hcore with ⟨hD, hQ0, hwj, hSp, hDS, hmx, hif⟩
    refine ⟨fun _ => ⟨hD, hQ0, hwj⟩, fun _ => ?_⟩
    dsimp only [B0_num]
    rw [hα_simp, hQa_simp]
    exact ⟨hSp, hDS, hmx, hwj, hif⟩
  · refine ⟨fun h => absurd h hr'2, fun h => absurd h (by omega)⟩

theorem case3_43_4_bounds
    (k p dt e3 t s ℓ M w dm d0 r st j : Nat)
    (hk : 1 ≤ k) (hp : 43 * k ≤ 4 * p)
    (ht : t + dt = 2 * k) (ht2 : 2 ≤ t)
    (hs : s + dt + e3 = 3 * k) (hℓ : ℓ = t + s)
    (h2M : p - ℓ < 2 * M) (hMℓ : M < ℓ)
    (hw : w = p - M) (hdm : dm = p - 2 * M)
    (hd0 : d0 = if 3 * M ≤ p then p - 3 * M else 0)
    (hr : r = ℓ - M) (hst : st < r) (h_tst : s * (t - j) ≤ t * st)
    (hj2 : 2 ≤ j) (hjt : j ≤ t) :
    let r' := r - st
    let s' := s - st
    let isRegB := 3 * M > p
    let m0 := (dm + 1) / 2
    let eps := 2 * m0 - dm
    let b2 := M - eps
    let D := if isRegB then 4 * b2 * j * (j - 1) else w * j * (j - 1)
    let S_num := if isRegB then 4 * s' * (j * (dm - eps) - b2) else s' * (2 * j * dm - w)
    let lhs0_num := if isRegB
      then s' * (j * j * (b2 * (dm + eps) + (dm - eps) * (dm - eps)) - 4 * b2 * j * dm)
      else s' * (j * j * dm * dm - w * j * dm)
    let Q0 := s' * (r' - 1)
    let α := r' - 1 - d0
    let β := (M - t + 1 + d0) * d0
    let Qa := α * dm + β
    let B0_num := lhs0_num - max Q0 Qa * D
    let U_gap := ℓ - 1 - dm
    t < M ∧ r < s ∧ dm + 1 ≤ ℓ ∧ 1 ≤ M - t ∧
    w < (M - t + 2) * dm ∧
    (d0 < r' →
      (2 ≤ r' → 0 < D ∧ Q0 * D < lhs0_num ∧ w ≤ j * dm) ∧
      (d0 + 2 ≤ r' → 0 < S_num ∧ D * α ≤ S_num * j ∧ max Q0 Qa * D < lhs0_num ∧ w ≤ j * dm ∧
        (if 2 * S_num < 3 * D
         then U_gap * ((6 * D * D - 4 * D * S_num) * α * α + 4 * D * S_num * α * dt) < 12 * S_num * (M - t + 1) * B0_num
         else U_gap * D * D * dt * α < 2 * S_num * (M - t + 1) * B0_num))) := by
  intro r' s' isRegB m0 eps b2 D S_num lhs0_num Q0 α β Qa B0_num U_gap
  have hℓ_5k : ℓ + 2 * dt + e3 = 5 * k := by omega
  have htM : t < M := by omega
  have hrs : r < s := by omega
  have hdm_ℓ : dm + 1 ≤ ℓ := by omega
  have hMt_pos : 1 ≤ M - t := by omega
  have hw_lt : w < (M - t + 2) * dm :=
    case3_43_4_w_lt k p dt e3 t s ℓ M w dm d0 r hk hp ht ht2 hs hℓ h2M hMℓ hw hdm hd0 hr
  refine ⟨htM, hrs, hdm_ℓ, hMt_pos, hw_lt, fun hd0_lt_r' => ?_⟩
  by_cases h3M : 3 * M ≤ p
  · have hd0_eq : d0 = p - 3 * M := by simp [hd0, h3M]
    dsimp only [D, S_num, lhs0_num, Q0, α, β, Qa, B0_num, U_gap, r', s', b2, eps, m0, isRegB]
    simp only [↓reduceIte, Nat.not_lt_of_ge h3M]
    exact case3_43_4_regimeA k p dt e3 t s ℓ M w dm d0 r st j hk hp ht ht2 hs hℓ h2M hMℓ hw hdm h3M hd0_eq hr hst h_tst hj2 hjt hd0_lt_r'
  · have hyes : isRegB := by dsimp only [isRegB]; omega
    have hd0_eq : d0 = 0 := by simp [hd0, h3M]
    dsimp only [D, S_num, lhs0_num, Q0, α, β, Qa, B0_num, U_gap, r', s', b2, eps, m0]
    simp only [hyes, ↓reduceIte]
    exact case3_43_4_regimeB k p dt e3 t s ℓ M w dm d0 r st j hk hp ht ht2 hs hℓ h2M hMℓ hw hdm h3M hd0_eq hr hst h_tst hj2 hjt hd0_lt_r'



end Erdos1182LowerBound

end
