module

public import Wilf.StairG2

/-!
# Theorem G: decomposition of the total weight, Lemma S
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable {S : Stair} {i j k : Fin 3}

theorem sum3z (h : D3 i j k) (f : Fin 3 → ℤ) : ∑ l, f l = f i + f j + f k := by
  have hu : (univ : Finset (Fin 3)) = {i, j, k} := by
    ext l
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact h.all l
  rw [hu, sum_insert (by simp [h.1, h.2.1]), sum_insert (by simp [h.2.2]), sum_singleton]
  ring

theorem two_le_n (h : D3 i j k) {c : ℕ} : 2 ≤ S.n i j c ↔ S.W j i c := by
  have : 2 ≤ S.n i j c ↔ 1 < S.ln i j c 0 := Iff.rfl
  rw [this, S.lt_ln h, W, pt_ij h]

theorem C_line (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : S.n i j (t j) = t i + 1
    ∧ S.en i j (t j) = t := by
  obtain ⟨h1, h2, -⟩ := mem_C.1 ht
  have e : S.n i j (t j) = t i + 1 := by
    have := S.mx_ln h h1
    rw [h2] at this
    exact this
  refine ⟨e, ?_⟩
  unfold en
  rw [e]
  apply ext3 h
  · rw [pt_i h]; omega
  · rw [pt_j h]
  · rw [pt_k h, h2]

theorem C_Tp (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : S.Tp i j (t j) := by
  unfold Tp
  rw [(C_line h ht).2]
  exact (mem_C.1 ht).1

theorem C_of_Tp (h : D3 i j k) {c : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ S.n i j c) (ht : S.Tp i j c) :
    S.en i j c ∈ S.C k ∧ S.en i j c j = c ∧ S.en i j c i = S.n i j c - 1 := by
  have e1 : S.en i j c i = S.n i j c - 1 := pt_i h _ _ _
  have e2 : S.en i j c j = c := pt_j h _ _ _
  have e3 : S.en i j c k = 0 := pt_k h _ _ _
  refine ⟨mem_C.2 ⟨ht, e3, fun l hl => ?_⟩, e2, e1⟩
  rcases h.all l with rfl | rfl | rfl
  · rw [e1]; omega
  · rw [e2]; exact hc
  · exact absurd rfl hl

theorem mem_As_iff (h : D3 i j k) {x : ℕ} : x ∈ S.As j ↔
    (1 ≤ x ∧ x < S.ax j) ∧ S.W j i x ∧ S.W j k x := by
  unfold As
  rw [mem_filter, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 i h.1, h2 k h.2.2.symm⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun l hl => ?_⟩
    rcases h.all l with rfl | rfl | rfl
    · exact h2
    · exact absurd rfl hl
    · exact h3

theorem mem_Ns_iff (h : D3 i j k) {x : ℕ} : x ∈ S.Ns j ↔
    (1 ≤ x ∧ x < S.ax j) ∧ ¬ (S.W j i x ∧ S.W j k x) := by
  unfold Ns
  rw [mem_filter, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 => h2 fun l hl => ?_⟩
    rcases h.all l with rfl | rfl | rfl
    · exact h3.1
    · exact absurd rfl hl
    · exact h3.2
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 ⟨h3 i h.1, h3 k h.2.2.symm⟩⟩

variable (S) in
open Classical in
/-- Lines at (A) points that do not end in a maximal element. -/
noncomputable def NR (i j k : Fin 3) : ℤ :=
  ∑ c ∈ (S.As j).filter (fun c => ¬ S.Tp i j c), S.wl i j k c

variable (S) in
/-- (A) lines of the corners whose other axis point is of type (B). -/
noncomputable def L1 (i j k : Fin 3) : ℤ :=
  ∑ t ∈ (S.Cn k j).filter (fun t => ¬ S.W i k (t i)), S.wl i j k (t j)

variable (S) in
/-- (A) lines of the corners with both axis points of type (A). -/
noncomputable def L2 (i j k : Fin 3) : ℤ :=
  ∑ t ∈ (S.Cn k j).filter (fun t => S.W i k (t i)), S.wl i j k (t j)

theorem NR_nonneg (h : D3 i j k) : 0 ≤ S.NR i j k := by
  classical
  refine sum_nonneg fun c hc => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hc
  exact wline_A h ((mem_As_iff h).1 h1).1.2 h2

theorem Cn_mem_As (h : D3 i j k) {t : V} (ht : t ∈ S.Cn k j) : t j ∈ S.As j := by
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  exact (mem_As_iff h).2 ⟨mem_Ico.1 (C_lt_ax h.ij h1), W_of_C h.ij h1, h2⟩

theorem sum_As (h : D3 i j k) :
    ∑ c ∈ S.As j, S.wl i j k c = S.L1 i j k + S.L2 i j k + S.NR i j k := by
  classical
  have e1 : S.L1 i j k + S.L2 i j k = ∑ t ∈ S.Cn k j, S.wl i j k (t j) := by
    unfold L1 L2
    rw [add_comm]
    exact sum_filter_add_sum_filter_not _ _ _
  have e2 : ∑ t ∈ S.Cn k j, S.wl i j k (t j)
      = ∑ c ∈ (S.As j).filter (fun c => S.Tp i j c), S.wl i j k c := by
    refine sum_nbij' (fun t => t j) (fun c => S.en i j c) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact mem_filter.2 ⟨Cn_mem_As h ht, C_Tp h (mem_filter.1 ht).1⟩
    · intro c hc
      obtain ⟨h1, h2⟩ := mem_filter.1 hc
      obtain ⟨⟨h3, -⟩, h4, h5⟩ := (mem_As_iff h).1 h1
      obtain ⟨a, b, -⟩ := C_of_Tp h h3 ((two_le_n h).2 h4) h2
      refine mem_filter.2 ⟨a, ?_⟩
      rw [b]; exact h5
    · intro t ht
      exact (C_line h (mem_filter.1 ht).1).2
    · intro c _
      exact pt_j h _ _ _
    · intro t _
      rfl
  rw [e1, e2]
  unfold NR
  exact (sum_filter_add_sum_filter_not _ _ _).symm

variable (S) in
/-- The total weight of the lines through the points of the axis `j`. -/
noncomputable def axw (i j k : Fin 3) : ℤ := ∑ c ∈ Ico 1 (S.ax j), (S.wl i j k c + S.wl k j i c)

theorem axw_std (h : D3 i j k) : ∑ c ∈ Ico 1 (S.ax j), S.wl (j + 1) j (j + 2) c
    + ∑ c ∈ Ico 1 (S.ax j), S.wl (j + 2) j (j + 1) c = S.axw i j k := by
  unfold axw
  rw [← sum_add_distrib]
  rcases d3_cases h.ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact sum_congr rfl fun c _ => add_comm _ _

variable (S) in
/-- The part of the axis `i`: (B) and (C) points, and the (A) lines of its corners. -/
noncomputable def Si (i j k : Fin 3) : ℤ :=
  ∑ x ∈ S.Ns i, (S.wl j i k x + S.wl k i j x) + S.L1 i j k + S.L1 i k j

theorem axw_split (h : D3 i j k) : S.axw i j k = ∑ x ∈ S.Ns j, (S.wl i j k x + S.wl k j i x)
    + (S.L1 i j k + S.L2 i j k + S.NR i j k) + (S.L1 k j i + S.L2 k j i + S.NR k j i) := by
  classical
  unfold axw
  have : ∑ c ∈ Ico 1 (S.ax j), (S.wl i j k c + S.wl k j i c)
      = ∑ c ∈ S.As j, (S.wl i j k c + S.wl k j i c)
        + ∑ c ∈ S.Ns j, (S.wl i j k c + S.wl k j i c) := by
    unfold As Ns
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [this, sum_add_distrib, sum_As h, sum_As h.rot.ij]
  ring

/-- **Decomposition** of the total weight. -/
theorem total (h : D3 i j k) : ∑ j, (∑ c ∈ Ico 1 (S.ax j), S.wl (j + 1) j (j + 2) c
        + ∑ c ∈ Ico 1 (S.ax j), S.wl (j + 2) j (j + 1) c)
    = S.Si i j k + S.Si j i k + S.Si k i j
      + (S.L2 i j k + S.L2 j i k + (S.L2 i k j + S.L2 k i j) + (S.L2 j k i + S.L2 k j i))
      + (S.NR i j k + S.NR j i k + S.NR i k j + S.NR k i j + S.NR j k i + S.NR k j i) := by
  rw [sum3z h, axw_std h, axw_std h.ij, axw_std h.jk, axw_split h, axw_split h.ij, axw_split h.jk]
  unfold Si
  have e1 : ∑ x ∈ S.Ns j, (S.wl i j k x + S.wl k j i x)
      = ∑ x ∈ S.Ns j, (S.wl i j k x + S.wl k j i x) := rfl
  ring

/-- The corners whose both axis points are of type (A). -/
theorem L2_pair (_h : D3 i j k) : S.L2 i j k + S.L2 j i k
    = ∑ t ∈ (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j)),
      (S.wl i j k (t j) + S.wl j i k (t i)) := by
  classical
  unfold L2 Cn
  rw [filter_filter, filter_filter, sum_add_distrib]
  congr 1
  · refine sum_congr (filter_congr fun t _ => ?_) fun _ _ => rfl
    exact and_comm

theorem L2_zero (h : D3 i j k) (hg : 2 ≤ S.g k) :
    (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j)) = ∅ := by
  refine eq_empty_of_forall_notMem fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
  obtain ⟨c1, c2, c3⟩ := mem_C.1 h1
  have h4 := S.mx_succ c1 k
  rw [upd_pt_k h, c2] at h4
  refine h4 ((S.mem_iff h _ _ _).2 ⟨C_mem h h1, ?_, ?_, fun hc => by omega⟩)
  · rw [pt_jk h]; exact h2
  · rw [pt_ij h, pt_jk h.ij]; exact h3

theorem gam_le_L2 (h : D3 i j k) (hg : S.g k = 1) :
    S.gam k ≤ ((S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j))).card := by
  classical
  refine card_le_card fun t ht => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  obtain ⟨a, b, c⟩ := S.lg_spec h h1 h2
  have gi := S.gpos i
  have gj := S.gpos j
  have hk0 : t k = 0 := by omega
  have hC : t ∈ S.C k := mem_C.2 ⟨h1, hk0, fun l hl => by
    rcases h.all l with rfl | rfl | rfl
    · omega
    · omega
    · exact absurd rfl hl⟩
  have n1 := S.lg_ne h h2 (by omega)
  have n2 := S.lg_ne h.ij h2 (by omega)
  have p1 := S.n_pos h.rot.ij (mem_Ico.1 (C_lt_ax h.ij hC)).2
  have p2 := S.n_pos h.rot' (mem_Ico.1 (C_lt_ax h hC)).2
  refine mem_filter.2 ⟨hC, ?_, ?_⟩
  · exact (two_le_n h.rot').1 (by omega)
  · exact (two_le_n h.rot.ij).1 (by omega)

end Wilf.Stair
