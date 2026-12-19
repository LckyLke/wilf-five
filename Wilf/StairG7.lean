module

public import Wilf.StairG6

/-!
# Theorem G: inner corners, the class (1,1,1)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

/-- The inner corner of the plane `k` at the end of a step. -/
theorem inner_step (h : D3 i j k) {x : ℕ} (hlt : S.n j i x < S.n j i (x - 1))
    (hpos : 1 ≤ S.n j i x) (hk : 1 ≤ S.g k) (gi : S.g i ≤ x) (gj : S.g j ≤ S.n j i x) :
    S.IsQ i j k 0 (pt i j x (S.n j i x) 0) := by
  refine ⟨fun hm => ?_, Nat.zero_le _, by rw [pt_k h]; omega, by rw [pt_i h]; exact gi,
    by rw [pt_j h]; exact gj, ?_, ?_⟩
  · rw [pt_ij h] at hm
    have : S.n j i x < S.n j i x := (S.lt_ln h.ij).2 hm
    omega
  · rw [pt_i h, update_i h, pt_ij h]
    exact (S.lt_ln h.ij).1 hlt
  · rw [pt_j h, update_j h, pt_ij h]
    exact (S.lt_ln h.ij).1 (show S.n j i x - 1 < S.n j i x by omega)

/-- The step after a corner that is not the last one. -/
theorem corner_step (h : D3 i j k) {t s : V} (ht : t ∈ S.C k) (hs : s ∈ S.C k) (hlt : s i < t i) :
    t j + 1 ≤ S.n j i (s i + 1) ∧ S.n j i (s i + 1) < S.n j i (s i + 1 - 1) := by
  have hsl := C_line h.ij hs
  constructor
  · have : t j < S.ln j i (s i + 1) 0 := by
      rw [S.lt_ln h.ij, ← pt_ij h]
      exact S.mono h (C_mem h ht) (by omega) le_rfl le_rfl
    exact this
  · rw [Nat.add_sub_cancel, hsl.1]
    by_contra hge
    have : s j < S.ln j i (s i + 1) 0 := by
      have : s j < S.n j i (s i + 1) := by omega
      exact this
    rw [S.lt_ln h.ij, ← pt_ij h] at this
    have h2 := S.mx_succ (mem_C.1 hs).1 i
    rw [upd_pt_i h, (mem_C.1 hs).2.1] at h2
    exact h2 this

/-- **(Q)** for a plane with `g_k = 1`. -/
theorem Tile.corners_le (hT : S.Tile p m) (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1)
    (Y : Finset V) (hY : Y ⊆ S.C k) (hY' : ∀ t ∈ Y, S.g i ≤ t i + 1 ∧ S.g j ≤ t j + 1) :
    Y.card ≤ 2 := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨t, ht, hmax⟩ := exists_max_image Y (fun v => v i) hne
    have hc := hT.condQ hg h 0 ((Y.erase t).image fun s => pt i j (s i + 1) (S.n j i (s i + 1)) 0)
      (fun r hr => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
        obtain ⟨h1, h2⟩ := mem_erase.1 hs
        have hlt : s i < t i := by
          rcases Nat.lt_or_ge (s i) (t i) with hh | hh
          · exact hh
          · exfalso
            exact h1 (C_inj h (hY h2) (hY ht) (le_antisymm (hmax s h2) hh))
        obtain ⟨a, b⟩ := corner_step h (hY ht) (hY h2) hlt
        exact inner_step h b (by omega) (by omega) (hY' s h2).1
          ((hY' t ht).2.trans a))
    rw [card_image_of_injOn, card_erase_of_mem ht, hk] at hc
    · omega
    · intro a ha b hb he
      have := congrFun he i
      simp only [pt_i h] at this
      exact C_inj h (hY (mem_erase.1 (mem_coe.1 ha)).2) (hY (mem_erase.1 (mem_coe.1 hb)).2) (by omega)

theorem tau_mem {i : Fin 3} (ht : S.tau i = 1) : av i (S.ax i - 1) ∈ S.mx := by
  unfold tau at ht
  by_contra hc
  rw [ite_eq_right hc] at ht
  omega

/-- The inner corner next to a maximal tip. -/
theorem tip_step (hF : S.Full) (h : D3 i j k) (ht : S.tau i = 1) (gi : S.g i ≤ S.n i j 1)
    (gj : S.g j = 1) (hk : 1 ≤ S.g k) : S.IsQ i j k 0 (pt i j (S.n i j 1) 1 0) := by
  have hn2 : 2 ≤ S.n i j 1 := (two_le_n h).2 (hF j i h.1.symm)
  have hlt : S.n i j 1 < S.ax i := by
    by_contra hge
    have : S.ax i - 1 < S.ln i j 1 0 := by
      have := hF.ax i
      have : S.ax i - 1 < S.n i j 1 := by omega
      exact this
    rw [S.lt_ln h] at this
    exact not_W_tip h (tau_mem ht) this
  refine ⟨fun hm => ?_, Nat.zero_le _, by rw [pt_k h]; omega, by rw [pt_i h]; exact gi,
    by rw [pt_j h, gj], ?_, ?_⟩
  · have : S.n i j 1 < S.n i j 1 := (S.lt_ln h).2 hm
    omega
  · rw [pt_i h, update_i h]
    exact (S.lt_ln h).1 (show S.n i j 1 - 1 < S.n i j 1 by omega)
  · rw [pt_j h, update_j h]
    have := av_mem.2 hlt
    rw [av_eq h] at this
    exact this

/-- A lower bound for `S_i` without conditions. -/
theorem Si_ge3 (h : D3 i j k) :
    -3 * (((S.Cc k i).card : ℤ) + (S.Cc j i).card) ≤ S.Si i j k := by
  classical
  have key : ∀ {j k : Fin 3}, D3 i j k → (S.Cc j i).card = 0 →
      -3 * ((S.Cc k i).card : ℤ) ≤ S.Si i j k := by
    intro j k h h0
    rw [Si_eq h h0]
    have h1 : ∀ x ∈ S.Ns i, (if x ∈ (S.Cc k i).image (fun t => t i) then (-3 : ℤ) else 0)
        ≤ S.Vx i j k x := by
      intro x hx
      by_cases hex : ∃ t ∈ S.Cc k i, t i = x
      · obtain ⟨t, ht, rfl⟩ := hex
        rw [ite_eq_left (mem_image_of_mem _ ht)]
        have h1 := Vx_corner h ht
        have h2 := psi3_ge (S.fr i j (t j))
        have h3 : -1 ≤ bB (t j + 1) := by
          have := (mem_C.1 (mem_filter.1 ht).1).2.2 j h.2.2
          rcases Nat.lt_or_ge (t j) 2 with hh | hh
          · have : t j = 1 := by omega
            rw [this, bB_two]
          · have := bB_big (n := t j + 1) (by omega); linarith
        split at h1 <;> linarith
      · have hx' : x ∉ (S.Cc k i).image (fun t => t i) := fun hm => by
          obtain ⟨t, ht, he⟩ := mem_image.1 hm
          exact hex ⟨t, ht, he⟩
        rw [ite_eq_right hx']
        push Not at hex
        exact (Vx_none h h0 hx hex).1
    refine le_trans ?_ (sum_le_sum h1)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : ((S.Ns i).filter fun x => x ∈ (S.Cc k i).image fun t => t i).card ≤ (S.Cc k i).card :=
      (card_le_card fun x hx => (mem_filter.1 hx).2).trans card_image_le
    have : (((S.Ns i).filter fun x => x ∈ (S.Cc k i).image fun t => t i).card : ℤ)
        ≤ (S.Cc k i).card := by exact_mod_cast this
    linarith
  rcases one_of_two (S := S) h with h0 | h0
  · have := key h.jk h0
    rw [Si_symm h, h0]
    push_cast
    linarith
  · have := key h h0
    rw [h0]
    push_cast
    linarith

/-- The number of maximal elements. -/
theorem mx_card_le (hax : ∀ l, 2 ≤ S.ax l) :
    S.mx.card ≤ ∑ l, S.tau l + ∑ k, (S.C k).card + S.mi.card := by
  classical
  have hK : S.mx.card = ∑ u ∈ S.T, if u ∈ S.mx then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext t
    rw [mem_filter]
    exact ⟨fun h => ⟨(S.mem_mx.1 h).1, h⟩, fun h => h.2⟩
  rw [hK, S.sum_split]
  have h0 : (if (0 : V) ∈ S.mx then 1 else 0) = 0 := by
    rw [ite_eq_right]
    intro hm
    have h := d3c 0
    have hT : av 0 1 ∈ S.T := av_mem.2 (by have := hax 0; omega)
    have := (S.mem_mx.1 hm).2 _ hT fun l => Nat.zero_le _
    have := congrFun this 0
    rw [av_eq h, pt_i h] at this
    exact absurd this (by norm_num)
  have h1 : ∀ l, ∑ u ∈ S.axp l, (if u ∈ S.mx then 1 else 0) ≤ S.tau l := by
    intro l
    have h := d3c l
    rw [sum_axp]
    have : ∀ x ∈ Ico 1 (S.ax l), (if av l x ∈ S.mx then 1 else 0)
        ≤ (if x = S.ax l - 1 then S.tau l else 0) := by
      intro x hx
      by_cases hm : av l x ∈ S.mx
      · have hl := S.last_of_mx h.ij (c := x) (by rw [← pt_ij h, ← av_eq h]; exact hm)
        have e : x = S.ax l - 1 := by omega
        rw [ite_eq_left hm, ite_eq_left e]
        unfold tau
        rw [← e, ite_eq_left hm]
      · rw [ite_eq_right hm]; exact Nat.zero_le _
    refine (sum_le_sum this).trans ?_
    rw [sum_ite_eq']
    split <;> omega
  have h2 : ∀ k, ∑ u ∈ S.pl k, (if u ∈ S.mx then 1 else 0) = (S.C k).card := by
    intro k
    rw [← card_filter, C]
  have h3 : ∑ u ∈ S.inn, (if u ∈ S.mx then 1 else 0) = S.mi.card := by
    rw [← card_filter, mi]
  rw [h0, sum_congr rfl fun k _ => h2 k, h3]
  have := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin 3))) => h1 l
  omega

theorem Gk_ge6 (h : D3 i j k) (hg : S.g k = 1) :
    -6 * (((S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j))).card : ℤ) ≤ S.Gk i j k := by
  refine le_trans ?_ (Gk_one h hg)
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
  have a := line_corner h (mem_filter.2 ⟨h1, h3⟩ : t ∈ S.Cn k j)
  have b := line_corner h.ij (mem_filter.2 ⟨h1, h2⟩ : t ∈ S.Cn k i)
  have := psi3_ge (S.fr i j (t j))
  have := psi3_ge (S.fr j i (t i))
  linarith

/-- One plane in the class (1,1,1). -/
theorem plane_111 (h : D3 i j k) (hg : S.g k = 1) :
    -6 * ((S.C k).card : ℤ) ≤ S.Gk i j k - 3 * ((S.Cc k i).card : ℤ) - 3 * (S.Cc k j).card := by
  have h1 := Gk_ge6 h hg
  have a := S.card_Cc_add k i
  have b := S.card_Cc_add k j
  have c : ((S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j))).card ≤ (S.Cn k i).card :=
    card_le_card fun t ht => by
      obtain ⟨h1, h2, -⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨h1, h2⟩
  have d : ((S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j))).card ≤ (S.Cn k j).card :=
    card_le_card fun t ht => by
      obtain ⟨h1, -, h2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨h1, h2⟩
  omega

/-- Two corners in a plane make the two axes long. -/
theorem ax_three (h : D3 i j k) (hc : 2 ≤ (S.C k).card) : 3 ≤ S.ax i := by
  obtain ⟨t, ht, s, hs, hne⟩ := one_lt_card.1 hc
  have a := (mem_Ico.1 (C_lt_ax h ht))
  have b := (mem_Ico.1 (C_lt_ax h hs))
  by_contra hlt
  exact hne (C_inj h ht hs (by omega))

/-- A maximal tip leaves room for one corner only, if `g = (1,1,1)`. -/
theorem Tile.tip_corners (hT : S.Tile p m) (hg : S.Pg) (h : D3 i j k) (hi : S.g i = 1)
    (hj : S.g j = 1) (hk : S.g k = 1) (ht : S.tau i = 1) : (S.C k).card ≤ 1 := by
  classical
  by_contra hc
  obtain ⟨t, htC, s, hsC, hne⟩ := one_lt_card.1 (by omega : 1 < (S.C k).card)
  have key : ∀ {t s : V}, t ∈ S.C k → s ∈ S.C k → s i < t i → False := by
    intro t s ht' hs hlt
    obtain ⟨a, b⟩ := corner_step h ht' hs hlt
    have t1 := (mem_C.1 ht').2.2 j h.2.2
    have q1 := inner_step h b (by omega) (by omega) (by omega) (by omega)
    have q2 := tip_step hg.full h ht (by rw [hi]; exact S.n_pos h (by have := hg.full.ax j; omega))
      hj (by omega)
    have hcc := hT.condQ hg h 0 {pt i j (s i + 1) (S.n j i (s i + 1)) 0, pt i j (S.n i j 1) 1 0}
      (fun r hr => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact q1
        · exact q2)
    rw [card_insert_of_notMem, card_singleton, hk] at hcc
    · omega
    · rw [mem_singleton]
      intro he
      have := congrFun he j
      rw [pt_j h, pt_j h] at this
      omega
  rcases Nat.lt_trichotomy (s i) (t i) with hh | hh | hh
  · exact key htC hsC hh
  · exact hne (C_inj h htC hsC hh.symm)
  · exact key hsC htC hh

/-- At most one tip is maximal, if `g = (1,1,1)`. -/
theorem Tile.one_tip (hT : S.Tile p m) (hg : S.Pg) (h : D3 i j k) (hi : S.g i = 1)
    (hj : S.g j = 1) (hk : S.g k = 1) (hti : S.tau i = 1) : S.tau j = 0 := by
  classical
  by_contra hne
  have htj : S.tau j = 1 := by have := tau_le (S := S) j; omega
  have hF := hg.full
  have n1 : 2 ≤ S.n i j 1 := (two_le_n h).2 (hF j i h.1.symm)
  have n2 : 2 ≤ S.n j i 1 := (two_le_n h.ij).2 (hF i j h.1)
  have q1 := tip_step hF h hti (by omega) hj (by omega)
  have q2 := tip_step hF h.ij htj (by omega) hi (by omega)
  have q2' : S.IsQ i j k 0 (pt j i (S.n j i 1) 1 0) := by
    obtain ⟨a, b, c, d, e, f, g⟩ := q2
    exact ⟨a, b, c, e, d, g, f⟩
  have hcc := hT.condQ hg h 0 {pt i j (S.n i j 1) 1 0, pt j i (S.n j i 1) 1 0}
    (fun r hr => by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact q1
      · exact q2')
  rw [card_insert_of_notMem, card_singleton, hk] at hcc
  · omega
  · rw [mem_singleton]
    intro he
    have := congrFun he i
    rw [pt_i h, pt_j h.ij] at this
    omega

theorem J_ge_5C (hF : S.Full) : 5 * C2 S.mx.card ≤ S.J := by
  have := J_ge_s hF (s := S.mx.card) (by omega)
  omega

theorem arith_111b {aj ak ci cj ck K : ℕ} {Si Sj Sk gk gj gi N y xki xji xkj xij xjk xik : ℤ}
    (h5 : -6 + (4 + Si) + (6 * (aj : ℤ) + Sj) + (6 * (ak : ℤ) + Sk)
      + (10 * ((0 : ℕ) : ℤ) - 2 * (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) + gk + gj + gi + N
      ≤ 2 * y) (n : 0 ≤ N) (s1 : -3 * (xki + xji) ≤ Si) (s2 : -3 * (xkj + xij) ≤ Sj)
    (s3 : -3 * (xjk + xik) ≤ Sk) (p1 : -6 * (ck : ℤ) ≤ gk - 3 * xki - 3 * xkj)
    (p2 : -6 * (cj : ℤ) ≤ gj - 3 * xji - 3 * xjk) (p3 : -6 * (ci : ℤ) ≤ gi - 3 * xij - 3 * xik)
    (c3 : ci ≤ 2) (a : ck ≤ 1) (b : cj ≤ 1) (hK : K ≤ 1 + 0 + 0 + (ci + cj + ck) + 0)
    (axj : 2 ≤ aj) (axk : 2 ≤ ak) (j3i : 2 ≤ ci → 3 ≤ aj) (k3i : 2 ≤ ci → 3 ≤ ak) :
    (2 ≤ y ∧ K ≤ 5) := by
  push_cast at h5
  by_cases hc : 2 ≤ ci
  · have := j3i hc
    have := k3i hc
    constructor <;> omega
  · constructor <;> omega

theorem arith_111a {ai aj ak ci cj ck K : ℕ} {Si Sj Sk gk gj gi N y xki xji xkj xij xjk xik : ℤ}
    (h5 : -6 + (6 * (ai : ℤ) + Si) + (6 * (aj : ℤ) + Sj) + (6 * (ak : ℤ) + Sk)
      + (10 * ((0 : ℕ) : ℤ) - 2 * (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) + gk + gj + gi + N
      ≤ 2 * y) (n : 0 ≤ N) (s1 : -3 * (xki + xji) ≤ Si) (s2 : -3 * (xkj + xij) ≤ Sj)
    (s3 : -3 * (xjk + xik) ≤ Sk) (p1 : -6 * (ck : ℤ) ≤ gk - 3 * xki - 3 * xkj)
    (p2 : -6 * (cj : ℤ) ≤ gj - 3 * xji - 3 * xjk) (p3 : -6 * (ci : ℤ) ≤ gi - 3 * xij - 3 * xik)
    (c1 : ck ≤ 2) (c2 : cj ≤ 2) (c3 : ci ≤ 2) (hK : K ≤ 0 + 0 + 0 + (ci + cj + ck) + 0)
    (axi : 2 ≤ ai) (axj : 2 ≤ aj) (axk : 2 ≤ ak) (j3i : 2 ≤ ci → 3 ≤ aj) (k3i : 2 ≤ ci → 3 ≤ ak)
    (i3k : 2 ≤ ck → 3 ≤ ai) (j3k : 2 ≤ ck → 3 ≤ aj) (i3j : 2 ≤ cj → 3 ≤ ai)
    (k3j : 2 ≤ cj → 3 ≤ ak) : (6 ≤ y ∧ K ≤ 6) := by
  push_cast at h5
  refine ⟨?_, by omega⟩
  have hsum : -6 + 6 * ((ai : ℤ) + aj + ak) - 6 * ((ci : ℤ) + cj + ck) ≤ 2 * y := by linarith
  clear h5 n s1 s2 s3 p1 p2 p3 hK
  by_cases hc : 2 ≤ ci
  · have := j3i hc
    have := k3i hc
    by_cases hc' : 2 ≤ cj
    · have := i3j hc'; omega
    · by_cases hc'' : 2 ≤ ck
      · have := i3k hc''; omega
      · omega
  · by_cases hc' : 2 ≤ cj
    · have := i3j hc'
      have := k3j hc'
      by_cases hc'' : 2 ≤ ck
      · have := j3k hc''; omega
      · omega
    · by_cases hc'' : 2 ≤ ck
      · have := i3k hc''; have := j3k hc''; omega
      · omega

theorem fin_111 {K : ℕ} {y C : ℤ} (hL : 2 * C = (K : ℤ) * K - K) (hK4 : 4 ≤ K)
    (hB : 0 ≤ 6 * (K : ℤ) - 4 - y) (hy : (6 ≤ y ∧ K ≤ 6) ∨ (2 ≤ y ∧ K ≤ 5)) :
    (6 * (K : ℤ) - 4 - y) * (6 * (K : ℤ) - 4 - y) ≤ 12 * (5 * C) - 24 := by
  rcases hy with ⟨hy, hK6⟩ | ⟨hy, hK5⟩
  · have hB2 : (6 * (K : ℤ) - 4 - y) * (6 * (K : ℤ) - 4 - y)
        ≤ (6 * (K : ℤ) - 10) * (6 * (K : ℤ) - 10) :=
      mul_le_mul (by linarith) (by linarith) hB (by omega)
    refine hB2.trans ?_
    interval_cases K <;> push_cast at hL ⊢ <;> omega
  · have hB2 : (6 * (K : ℤ) - 4 - y) * (6 * (K : ℤ) - 4 - y)
        ≤ (6 * (K : ℤ) - 6) * (6 * (K : ℤ) - 6) :=
      mul_le_mul (by linarith) (by linarith) hB (by omega)
    refine hB2.trans ?_
    interval_cases K <;> push_cast at hL ⊢ <;> omega

/-- **Class (1,1,1).** -/
theorem Tile.class_111 (hT : S.Tile p m) (hg : S.Pg) (h1 : ∀ l, S.g l = 1)
    (hm13 : 13 ≤ S.T.card) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have hF := hg.full
  have hinn : S.inn = ∅ := eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨hT, hp⟩ := mem_filter.1 hu
    exact S.gnot (S.down hT fun l => by rw [h1 l]; exact hp l)
  have hin1 : ∀ l, (S.in1 l).card = 0 := fun l => by
    rw [in1_sub, hinn]; rfl
  have hmi : S.mi.card = 0 := by unfold mi; rw [hinn]; rfl
  -- a maximal tip, or none
  obtain ⟨i, j, k, h, hjk⟩ : ∃ i j k : Fin 3, D3 i j k ∧ S.tau j = 0 ∧ S.tau k = 0 := by
    have hd : D3 (0 : Fin 3) 1 2 := by unfold D3; decide
    have tl := tau_le (S := S)
    by_cases h0 : S.tau 0 = 1
    · exact ⟨0, 1, 2, hd, hT.one_tip hg hd (h1 _) (h1 _) (h1 _) h0,
        hT.one_tip hg hd.jk (h1 _) (h1 _) (h1 _) h0⟩
    · by_cases h2 : S.tau 1 = 1
      · exact ⟨1, 0, 2, hd.ij, by have := tl 0; omega,
          hT.one_tip hg hd.rot (h1 _) (h1 _) (h1 _) h2⟩
      · exact ⟨2, 0, 1, hd.rot', by have := tl 0; omega, by have := tl 1; omega⟩
  obtain ⟨htj, htk⟩ := hjk
  have h5 := five hF.ax h
  rw [hinn, card_empty, hin1, hin1, hin1] at h5
  have n := NRs_nonneg (S := S) h
  have s1 := Si_ge3 (S := S) h
  have s2 := Si_ge3 (S := S) h.ij
  have s3 := Si_ge3 (S := S) h.rot'
  have p1 := plane_111 h (h1 k)
  have p2 := plane_111 h.jk (h1 j)
  have p3 := plane_111 h.rot (h1 i)
  have c1 := hT.corners_le hg h (h1 k) (S.C k) (Subset.refl _) fun t _ => by
    rw [h1 i, h1 j]; omega
  have c2 := hT.corners_le hg h.jk (h1 j) (S.C j) (Subset.refl _) fun t _ => by
    rw [h1 i, h1 k]; omega
  have c3 := hT.corners_le hg h.rot (h1 i) (S.C i) (Subset.refl _) fun t _ => by
    rw [h1 j, h1 k]; omega
  have hK := mx_card_le hF.ax
  rw [sum3 h, sum3 h fun k => (S.C k).card, hmi, htj, htk] at hK
  have tj : S.tp j = 6 * (S.ax j : ℤ) := by
    rcases tp_cases hF.ax j with ⟨h, -⟩ | ⟨-, h, -⟩
    · omega
    · exact h
  have tk : S.tp k = 6 * (S.ax k : ℤ) := by
    rcases tp_cases hF.ax k with ⟨h, -⟩ | ⟨-, h, -⟩
    · omega
    · exact h
  have axj := hF.ax j
  have axk := hF.ax k
  have axi := hF.ax i
  have j3i : 2 ≤ (S.C i).card → 3 ≤ S.ax j := ax_three h.rot
  have k3i : 2 ≤ (S.C i).card → 3 ≤ S.ax k := ax_three h.rot.ij
  have i3k : 2 ≤ (S.C k).card → 3 ≤ S.ax i := ax_three h
  have j3k : 2 ≤ (S.C k).card → 3 ≤ S.ax j := ax_three h.ij
  have i3j : 2 ≤ (S.C j).card → 3 ≤ S.ax i := ax_three h.jk
  have k3j : 2 ≤ (S.C j).card → 3 ≤ S.ax k := ax_three h.jk.ij
  have hJ := J_ge_5C hF
  have hL := two_C2_int S.mx.card
  have hy : (6 ≤ S.yy ∧ S.mx.card ≤ 6) ∨ (2 ≤ S.yy ∧ S.mx.card ≤ 5) := by
    rcases tp_cases hF.ax i with ⟨ht, hv⟩ | ⟨ht, hv, -⟩
    · right
      have a := hT.tip_corners hg h (h1 _) (h1 _) (h1 _) ht
      have b := hT.tip_corners hg h.jk (h1 _) (h1 _) (h1 _) ht
      rw [hv, tj, tk] at h5
      rw [ht] at hK
      exact arith_111b h5 n s1 s2 s3 p1 p2 p3 c3 a b hK axj axk j3i k3i
    · left
      rw [hv, tj, tk] at h5
      rw [ht] at hK
      exact arith_111a h5 n s1 s2 s3 p1 p2 p3 c1 c2 c3 hK axi axj axk j3i k3i i3k j3k i3j k3j
  refine final (L := ((5 * C2 S.mx.card : ℕ) : ℤ)) hm13 ?_ (by exact_mod_cast hJ) ?_ ?_
  · rcases hy with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  · intro hK4 hB
    push_cast
    exact fin_111 hL hK4 hB hy
  · intro hK2
    have : C2 2 ≤ C2 S.mx.card := C2_mono hK2
    have e : C2 2 = 1 := by decide
    have : 2 ≤ 5 * C2 S.mx.card := by omega
    exact_mod_cast this

end Wilf.Stair
