module

public import Wilf.StairB3
public import Wilf.StairG9

/-!
# Theorem G, class (1,1,c): the partition (1') and the Z-lemmas
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

/-! ### A version of Lemma S with a cut -/

/-- The value of a point `x e_i` of the (B), (C) part; the (A) line of its corner in the plane `k`
counts only if the other coordinate is less than `N`. -/
noncomputable def Uc (S : Stair) (i j k : Fin 3) (N x : ℕ) : ℤ :=
  S.wl j i k x + S.wl k i j x
    + ∑ t ∈ ((S.Cn k j).filter (fun t => ¬ S.W i k (t i))).filter (fun t => t i = x),
        (if t j < N then S.wl i j k (t j) else 0)

theorem Uc_corner (h : D3 i j k) (N : ℕ) {t : V} (ht : t ∈ S.Cc k i) :
    bB (t j + 1) + (if S.W j k (t j) ∧ t j < N then psi3 (S.fr i j (t j)) else 0)
      ≤ S.Uc i j k N (t i) := by
  classical
  obtain ⟨hC, hW⟩ := mem_filter.1 ht
  have hx := mem_Ico.1 (C_lt_ax h hC)
  have hWj := W_of_C h hC
  have hl := C_line h.ij hC
  have hp := wpoint_B h.ij hx.1 hx.2 ((two_le_n h.ij).2 hWj) (n_eq_one h.rot' hx.2 hW)
    (C_Tp h.ij hC)
  rw [hl.1] at hp
  unfold Uc
  by_cases hj : S.W j k (t j)
  · have htn : t ∈ S.Cn k j := mem_filter.2 ⟨hC, hj⟩
    have hs : ((S.Cn k j).filter (fun s => ¬ S.W i k (s i))).filter (fun s => s i = t i) = {t} :=
      Subset.antisymm (corner_unique h hC)
        (singleton_subset_iff.2 (mem_filter.2 ⟨mem_filter.2 ⟨htn, hW⟩, rfl⟩))
    rw [hs, sum_singleton]
    have := line_corner h htn
    by_cases hN : t j < N
    · rw [ite_eq_left ⟨hj, hN⟩, ite_eq_left hN]; linarith
    · rw [ite_eq_right (fun hh => hN hh.2), ite_eq_right hN]; linarith
  · rw [ite_eq_right (fun hh => hj hh.1)]
    have hs : ((S.Cn k j).filter (fun s => ¬ S.W i k (s i))).filter (fun s => s i = t i) = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      have := mem_singleton.1 (corner_unique h hC hs)
      subst this
      exact hj (mem_filter.1 (mem_filter.1 (mem_filter.1 hs).1).1).2
    rw [hs, sum_empty]
    linarith

/-- (C) point that is not the last point of its axis. -/
theorem wpoint_C' (h : D3 i j k) {c : ℕ} (hn : S.n i j c = 1) (hn' : S.n k j c = 1)
    (hc : c + 1 < S.ax j) : 4 ≤ S.wl i j k c + S.wl k j i c := by
  have hm : pt i j 0 c 0 ∉ S.mx := fun hm => by
    have := last_of_mx h hm
    omega
  have e1 := en_short h hn
  have e2 : S.en k j c = pt i j 0 c 0 := by rw [en_short h.rot.ij hn', pt_companion h]
  have t1 : ¬ S.Tp i j c := by unfold Tp; rw [e1]; exact hm
  have t2 : ¬ S.Tp k j c := by unfold Tp; rw [e2]; exact hm
  have n1 : ¬ S.Real i j c := fun hR => t2 (S.R1_of_len_one h hR t1 hn).1
  have n2 : ¬ S.Real k j c := fun hR => t1 (S.R1_of_len_one h.rot.ij hR t2 hn').1
  have a := wl_shortN h hn n1
  have b := wl_shortN h.rot.ij hn' n2
  have : (0 : ℤ) ≤ (S.h1 (S.en i j c) : ℤ) := by positivity
  have : (0 : ℤ) ≤ (S.h1 (S.en k j c) : ℤ) := by positivity
  linarith

theorem Uc_none (h : D3 i j k) (N : ℕ) (h0 : (S.Cc j i).card = 0) {x : ℕ} (hx : x ∈ S.Ns i)
    (hn : ∀ t ∈ S.Cc k i, t i ≠ x) : 0 ≤ S.Uc i j k N x ∧ (S.W i j x → 9 ≤ S.Uc i j k N x)
      ∧ (x + 1 < S.ax i → 4 ≤ S.Uc i j k N x) := by
  classical
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := (mem_Ns_iff h.ij).1 hx
  have hs : ((S.Cn k j).filter (fun s => ¬ S.W i k (s i))).filter (fun s => s i = x) = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact hn s (mem_filter.2 ⟨(mem_filter.1 h3).1, h4⟩) h2
  unfold Uc
  rw [hs, sum_empty, add_zero]
  by_cases hj : S.W i j x
  · have hk : ¬ S.W i k x := fun hk => hx3 ⟨hj, hk⟩
    have hn2 := (two_le_n h.ij).2 hj
    have hT : ¬ S.Tp j i x := fun hT => by
      obtain ⟨a, b, -⟩ := C_of_Tp h.ij hx1 hn2 hT
      exact hn _ (mem_filter.2 ⟨a, by rw [b]; exact hk⟩) b
    have := wpoint_B' h.ij hx2 hn2 (n_eq_one h.rot' hx2 hk) hT
    exact ⟨by linarith, fun _ => this, fun _ => by linarith⟩
  · by_cases hk : S.W i k x
    · have hn2 := (two_le_n h.jk.ij).2 hk
      have hT : ¬ S.Tp k i x := fun hT => by
        obtain ⟨a, b, -⟩ := C_of_Tp h.jk.ij hx1 hn2 hT
        have : S.en k i x ∈ S.Cc j i := mem_filter.2 ⟨a, by rw [b]; exact hj⟩
        rw [card_eq_zero.1 h0] at this
        exact absurd this (notMem_empty _)
      have := wpoint_B' h.jk.ij hx2 hn2 (n_eq_one h.ij hx2 hj) hT
      exact ⟨by linarith, fun hj' => absurd hj' hj, fun _ => by linarith⟩
    · have a1 := n_eq_one h.ij hx2 hj
      have a2 := n_eq_one h.jk.ij hx2 hk
      have := wpoint_C h.ij a1 a2
      exact ⟨by linarith, fun hj' => absurd hj' hj, fun hl => wpoint_C' h.ij a1 a2 hl⟩

/-- A point whose corner (if any) has second coordinate at least 2. -/
theorem Uc_big (h : D3 i j k) (N : ℕ) (h0 : (S.Cc j i).card = 0) {x : ℕ} (hx : x ∈ S.Ns i)
    (hn : ∀ t ∈ S.Cc k i, t i = x → 2 ≤ t j) : 0 ≤ S.Uc i j k N x ∧ (S.W i j x → 2 ≤ S.Uc i j k N x)
      ∧ (x + 1 < S.ax i → 2 ≤ S.Uc i j k N x) := by
  by_cases hex : ∃ t ∈ S.Cc k i, t i = x
  · obtain ⟨t, ht, rfl⟩ := hex
    have h1 := Uc_corner h N ht
    have h2 := bB_big (n := t j + 1) (by have := hn t ht rfl; omega)
    have h3 := psi3_ge (S.fr i j (t j))
    have : 2 ≤ S.Uc i j k N (t i) := by
      split at h1 <;> linarith
    exact ⟨by linarith, fun _ => this, fun _ => this⟩
  · push Not at hex
    have := Uc_none h N h0 hx hex
    exact ⟨this.1, fun hW => by have := this.2.1 hW; linarith, fun hl => by
      have := this.2.2 hl; linarith⟩

/-- **Lemma S** with a cut, one plane. -/
theorem lemU (hF : S.Full) (h : D3 i j k) (hg : ¬ (S.g j = 1 ∧ S.g k = 1)) {N : ℕ} (hN : 2 ≤ N)
    (h0 : (S.Cc j i).card = 0) : -2 ≤ ∑ x ∈ S.Ns i, S.Uc i j k N x := by
  classical
  by_cases hall : ∀ t ∈ S.Cc k i, 2 ≤ t j
  · have : 0 ≤ ∑ x ∈ S.Ns i, S.Uc i j k N x :=
      sum_nonneg fun x hx => (Uc_big h N h0 hx fun t ht _ => hall t ht).1
    linarith
  · push Not at hall
    obtain ⟨t, ht, ht1⟩ := hall
    obtain ⟨hC, hW⟩ := mem_filter.1 ht
    have htj : t j = 1 := by have := (mem_C.1 hC).2.2 j h.2.2; omega
    have hx := mem_Ico.1 (C_lt_ax h hC)
    have hmem : t i ∈ S.Ns i := (mem_Ns_iff h.ij).2 ⟨hx, fun h3 => hW h3.2⟩
    have hother : ∀ x ∈ (S.Ns i).erase (t i), 0 ≤ S.Uc i j k N x
        ∧ (S.W i j x → 2 ≤ S.Uc i j k N x) := by
      intro x hx'
      obtain ⟨h1, h2⟩ := mem_erase.1 hx'
      have := Uc_big h N h0 h2 fun s hs hsx => by
        by_contra hlt
        have hsC := (mem_filter.1 hs).1
        have : s j = t j := by have := (mem_C.1 hsC).2.2 j h.2.2; omega
        have := C_inj h.ij hsC hC this
        rw [this] at hsx
        exact h1 hsx.symm
      exact ⟨this.1, this.2.1⟩
    have hv := Uc_corner h N ht
    have hWj : S.W j k (t j) := by rw [htj]; exact hF j k h.2.2
    rw [ite_eq_left ⟨hWj, by omega⟩, htj, bB_two] at hv
    rw [← add_sum_erase _ _ hmem]
    have hnn : 0 ≤ ∑ x ∈ (S.Ns i).erase (t i), S.Uc i j k N x :=
      sum_nonneg fun x hx => (hother x hx).1
    by_cases hf : S.fr i j 1 = 2
    · rw [hf, psi3_vals.2.2] at hv
      have hl := C_line h hC
      rw [htj] at hl
      have hTp : S.Tp i j 1 := by have := C_Tp h hC; rwa [htj] at this
      have hn : 1 ≤ S.n i j 1 := by omega
      have hxi := S.xi_lt_of_Tp h hn hTp
      have hnk : 2 ≤ S.n k j 1 := (two_le_n h.rot.ij).2 (hF j k h.2.2)
      have hxp := (S.xi_pos_iff h 1).2 hnk
      have hcl := S.xi_class h hnk hxi
      have hbe : ¬ (S.g k = 1 ∧ S.g j ≤ 1) := fun hc => hg ⟨by have := S.gpos j; omega, hc.1⟩
      rw [ite_eq_right hbe] at hcl
      have hfr : S.n i j 1 = S.xi i j 1 + 2 := by unfold fr at hf; omega
      have hx' : S.xi i j 1 = t i - 1 := by omega
      have hti : 2 ≤ t i := by omega
      have hmem' : t i - 1 ∈ (S.Ns i).erase (t i) := by
        refine mem_erase.2 ⟨by omega, (mem_Ns_iff h.ij).2 ⟨⟨by omega, by omega⟩, fun h3 => ?_⟩⟩
        have h4 : pt i k (t i - 1) 1 0 ∈ S.T := h3.2
        rw [← pt_jk h] at h4
        have h5 : t i - 1 < S.ln i j 0 1 := (S.lt_ln h).2 h4
        omega
      have hW' : S.W i j (t i - 1) := S.W_mono h.jk (by omega) (W_of_C h hC)
      have h6 := (hother _ hmem').2 hW'
      have h7 := single_le_sum (f := fun x => S.Uc i j k N x) (fun x hx => (hother x hx).1) hmem'
      linarith
    · have := psi3_ge' hf
      linarith

/-! ### The partition -/

/-- The lines in direction `i` through the (A) points of the axis `j` and the points `z e_k`,
`z < g_k`. -/
noncomputable def Dir (S : Stair) (i j k : Fin 3) : ℤ :=
  ∑ y ∈ S.As j, S.wl i j k y + ∑ z ∈ Ico 1 (S.g k), S.wl i k j z

/-- The (B) and (C) points of the axis `i`. -/
noncomputable def BC (S : Stair) (i j k : Fin 3) : ℤ :=
  ∑ x ∈ S.Ns i, (S.wl j i k x + S.wl k i j x)

noncomputable def Zz (S : Stair) (i j k : Fin 3) : ℤ := S.BC i j k + S.Dir i j k

open Classical in
/-- The lines of `Dir` that do not end in a maximal element. -/
noncomputable def NRt (S : Stair) (i j k : Fin 3) : ℤ :=
  S.NR i j k + ∑ z ∈ (Ico 1 (S.g k)).filter (fun z => ¬ S.Tp i k z), S.wl i k j z

theorem axw_As (_h : D3 i j k) : S.axw j i k = ∑ x ∈ S.As i, S.wl j i k x + ∑ x ∈ S.As i, S.wl k i j x
    + S.BC i j k := by
  classical
  unfold axw BC
  rw [← sum_add_distrib]
  unfold As Ns
  exact (sum_filter_add_sum_filter_not _ _ _).symm

namespace Cls11
variable (H : S.Cls11 i j k)
include H

/-- **(1')** -/
theorem partition : -6 + (S.tp i + S.Zz i j k) + (S.tp j + S.Zz j i k) + S.B3 i j k
    + (∑ u ∈ S.inn, ww u - (S.gam k : ℤ) * (6 * S.g k - 4)) ≤ 2 * S.yy := by
  have h := H.h
  have h1 := S.master H.full.ax
  have ei := axw_As (S := S) h
  have ej := axw_As (S := S) h.ij
  have ek : S.axw i k j = ∑ z ∈ Ico 1 (S.g k), S.wl i k j z + ∑ z ∈ Ico 1 (S.g k), S.wl j k i z
      + ∑ c ∈ Ico (S.g k) (S.ax k), (S.wl i k j c + S.wl j k i c) := by
    unfold axw
    rw [← sum_add_distrib]
    have := H.gk
    have := H.gk_lt_ax
    rw [sum_Ico_consecutive _ (by omega) (by omega)]
  rw [sum3z h, sum3z h, sum3z h, sum3z h, axw_std h.ij, axw_std h, axw_std h.jk, ei, ej, ek,
    H.gi, H.gj] at h1
  have h2 := sum_ww (S := S) h
  rw [h2]
  unfold Zz Dir B3 tp
  push_cast at h1 ⊢
  linarith

theorem NR_low_nonneg {z : ℕ} (hz : z ∈ Ico 1 (S.g k)) (hT : ¬ S.Tp i k z) : 0 ≤ S.wl i k j z := by
  have := mem_Ico.1 hz
  have := H.gk_lt_ax
  exact wline_A H.h.jk (by omega) hT

theorem NRt_nonneg : 0 ≤ S.NRt i j k := by
  classical
  unfold NRt
  have h1 := NR_nonneg (S := S) H.h
  have h2 : 0 ≤ ∑ z ∈ (Ico 1 (S.g k)).filter (fun z => ¬ S.Tp i k z), S.wl i k j z :=
    sum_nonneg fun z hz => by
      obtain ⟨a, b⟩ := mem_filter.1 hz
      exact H.NR_low_nonneg a b
  linarith

/-- Points `z e_k` with `z < g_k` are of type (A). -/
theorem Wki_low {z : ℕ} (hz : z < S.g k) : S.W k i z :=
  H.Wki.2 (S.mono H.h H.p10 le_rfl le_rfl hz.le)

theorem Wkj_low {z : ℕ} (hz : z < S.g k) : S.W k j z :=
  H.Wkj.2 (S.mono H.h H.p01 le_rfl le_rfl hz.le)

/-- The lines of `Dir` at low levels that end in a maximal element. -/
theorem sum_low_Tp : ∑ z ∈ Ico 1 (S.g k), S.wl i k j z
    = ∑ t ∈ (S.Cn j k).filter (fun t => ¬ S.W i j (t i)),
        (if t k < S.g k then S.wl i k j (t k) else 0)
      + (S.NRt i j k - S.NR i j k) := by
  classical
  unfold NRt
  rw [← sum_filter_add_sum_filter_not (Ico 1 (S.g k)) (fun z => S.Tp i k z), add_sub_cancel_left]
  congr 1
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun t => t k) (fun z => S.en i k z) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    have hC := (mem_filter.1 (mem_filter.1 h1).1).1
    have h3 := (mem_C.1 hC).2.2 k H.h.2.2.symm
    exact mem_filter.2 ⟨mem_Ico.2 ⟨h3, h2⟩, C_Tp H.h.jk hC⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    obtain ⟨h3, h4⟩ := mem_Ico.1 h1
    obtain ⟨a, b, -⟩ := C_of_Tp H.h.jk h3 ((two_le_n H.h.jk).2 (H.Wki_low h4)) h2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨a, ?_⟩, fun hW => ?_⟩, ?_⟩
    · rw [b]; exact H.Wkj_low h4
    · have := H.As_high a hW
      omega
    · rw [b]; exact h4
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact (C_line H.h.jk (mem_filter.1 (mem_filter.1 h1).1).1).2
  · intro z _
    exact pt_j H.h.jk _ _ _
  · intro t _
    rfl

theorem sum_As_dir : ∑ y ∈ S.As j, S.wl i j k y = S.L1 i j k + S.NR i j k := by
  have h1 := sum_As (S := S) H.h
  have h2 : S.L2 i j k = 0 := by
    unfold L2
    have : (S.Cn k j).filter (fun t => S.W i k (t i)) = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨a, b⟩ := mem_filter.1 ht
      obtain ⟨c, d⟩ := mem_filter.1 a
      have h3 := L2_zero (S := S) H.h H.gk
      have : t ∈ (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j)) := mem_filter.2 ⟨c, b, d⟩
      rw [h3] at this
      exact absurd this (notMem_empty _)
    rw [this, sum_empty]
  linarith

/-- The total of the axis `i`, if its corners lie in the plane `k`. -/
theorem Zz_a (h0 : (S.Cc j i).card = 0) :
    S.Zz i j k = ∑ x ∈ S.Ns i, S.Uc i j k (S.ax j) x + S.NRt i j k := by
  classical
  have e1 := H.sum_As_dir
  have e2 := H.sum_low_Tp
  have e3 : (S.Cn j k).filter (fun t => ¬ S.W i j (t i)) = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨a, b⟩ := mem_filter.1 ht
    have : t ∈ S.Cc j i := mem_filter.2 ⟨(mem_filter.1 a).1, b⟩
    rw [card_eq_zero.1 h0] at this
    exact absurd this (notMem_empty _)
  rw [e3, sum_empty] at e2
  have e4 : S.L1 i j k = ∑ x ∈ S.Ns i,
      ∑ t ∈ ((S.Cn k j).filter (fun t => ¬ S.W i k (t i))).filter (fun t => t i = x),
        (if t j < S.ax j then S.wl i j k (t j) else 0) := by
    unfold L1
    rw [sum_fiberwise_of_maps_to (g := fun t : V => t i) (fun t ht => ?_)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨a, -⟩ := mem_filter.1 ht
      rw [ite_eq_left (mem_Ico.1 (C_lt_ax H.h.ij (mem_filter.1 a).1)).2]
    · obtain ⟨h1, h2⟩ := mem_filter.1 ht
      exact (mem_Ns_iff H.h.ij).2 ⟨mem_Ico.1 (C_lt_ax H.h (mem_filter.1 h1).1), fun h3 => h2 h3.2⟩
  unfold Zz BC Dir Uc
  rw [sum_add_distrib (s := S.Ns i) (f := fun x => S.wl j i k x + S.wl k i j x), ← e4, e1, e2]
  ring

/-- The total of the axis `i`, if its corners lie in the plane `j`. -/
theorem Zz_b (h0 : (S.Cc k i).card = 0) :
    S.Zz i j k = ∑ x ∈ S.Ns i, S.Uc i k j (S.g k) x + S.NRt i j k := by
  classical
  have e1 := H.sum_As_dir
  have e2 := H.sum_low_Tp
  have e3 : S.L1 i j k = 0 := by
    unfold L1
    have : (S.Cn k j).filter (fun t => ¬ S.W i k (t i)) = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨a, b⟩ := mem_filter.1 ht
      have : t ∈ S.Cc k i := mem_filter.2 ⟨(mem_filter.1 a).1, b⟩
      rw [card_eq_zero.1 h0] at this
      exact absurd this (notMem_empty _)
    rw [this, sum_empty]
  have e4 : ∑ t ∈ (S.Cn j k).filter (fun t => ¬ S.W i j (t i)),
        (if t k < S.g k then S.wl i k j (t k) else 0) = ∑ x ∈ S.Ns i,
      ∑ t ∈ ((S.Cn j k).filter (fun t => ¬ S.W i j (t i))).filter (fun t => t i = x),
        (if t k < S.g k then S.wl i k j (t k) else 0) := by
    rw [sum_fiberwise_of_maps_to (g := fun t : V => t i) (fun t ht => ?_)]
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact (mem_Ns_iff H.h.ij).2 ⟨mem_Ico.1 (C_lt_ax H.h.jk (mem_filter.1 h1).1), fun h3 => h2 h3.1⟩
  unfold Zz BC Dir Uc
  rw [sum_add_distrib (s := S.Ns i) (f := fun x => S.wl k i j x + S.wl j i k x), ← e4, e1, e2, e3]
  have : ∑ x ∈ S.Ns i, (S.wl k i j x + S.wl j i k x) = ∑ x ∈ S.Ns i, (S.wl j i k x + S.wl k i j x) :=
    sum_congr rfl fun x _ => add_comm _ _
  rw [this]
  ring

end Cls11

/-- Some line of `Dir` with `xi ≥ 2` is not realized. -/
def NL2 (S : Stair) (i j k : Fin 3) : Prop :=
  (∃ y ∈ S.As j, ¬ S.Tp i j y ∧ ¬ S.Real i j y ∧ 2 ≤ S.xi i j y)
    ∨ ∃ z, 1 ≤ z ∧ z < S.g k ∧ ¬ S.Tp i k z ∧ ¬ S.Real i k z ∧ 2 ≤ S.xi i k z

namespace Cls11
variable (H : S.Cls11 i j k)
include H

theorem NRt_ge_y {y : ℕ} (hy : y ∈ S.As j) (hT : ¬ S.Tp i j y) : S.wl i j k y ≤ S.NRt i j k := by
  classical
  have h1 : S.wl i j k y ≤ S.NR i j k := by
    unfold NR
    refine single_le_sum (f := fun c => S.wl i j k c) (fun x hx => ?_) (mem_filter.2 ⟨hy, hT⟩)
    obtain ⟨a, b⟩ := mem_filter.1 hx
    exact wline_A H.h ((mem_As_iff H.h).1 a).1.2 b
  have h2 : 0 ≤ ∑ z ∈ (Ico 1 (S.g k)).filter (fun z => ¬ S.Tp i k z), S.wl i k j z :=
    sum_nonneg fun z hz => by
      obtain ⟨a, b⟩ := mem_filter.1 hz
      exact H.NR_low_nonneg a b
  unfold NRt
  linarith

theorem NRt_ge_z {z : ℕ} (hz : 1 ≤ z) (hz' : z < S.g k) (hT : ¬ S.Tp i k z) :
    S.wl i k j z ≤ S.NRt i j k := by
  classical
  have h1 := NR_nonneg (S := S) H.h
  have h2 : S.wl i k j z ≤ ∑ z ∈ (Ico 1 (S.g k)).filter (fun z => ¬ S.Tp i k z), S.wl i k j z := by
    refine single_le_sum (f := fun c => S.wl i k j c) (fun x hx => ?_)
      (mem_filter.2 ⟨mem_Ico.2 ⟨hz, hz'⟩, hT⟩)
    obtain ⟨a, b⟩ := mem_filter.1 hx
    exact H.NR_low_nonneg a b
  unfold NRt
  linarith

theorem NRt_8 (hN : S.NL2 i j k) : 8 ≤ S.NRt i j k := by
  rcases hN with ⟨y, hy, h1, h2, h3⟩ | ⟨z, hz, hz', h1, h2, h3⟩
  · exact (wl_N2 H.h h2 h3).trans (H.NRt_ge_y hy h1)
  · exact (wl_N2 H.h.jk h2 h3).trans (H.NRt_ge_z hz hz' h1)

theorem not_g_k : ¬ (S.g j = 1 ∧ S.g k = 1) := fun hh => by have := H.gk; omega

theorem not_g_k' : ¬ (S.g k = 1 ∧ S.g j = 1) := fun hh => by have := H.gk; omega

/-- **(Z2)** -/
theorem Z2 : -2 + S.NRt i j k ≤ S.Zz i j k := by
  rcases one_of_two (S := S) H.h with h0 | h0
  · rw [H.Zz_b h0]
    have := lemU H.full H.h.jk H.not_g_k' (N := S.g k) H.gk h0
    linarith
  · rw [H.Zz_a h0]
    have := lemU H.full H.h H.not_g_k (N := S.ax j) (H.full.ax j) h0
    linarith

/-- **(Z1)** -/
theorem Z1 {y z : ℕ} (hy : y ∈ S.As j) (hTy : S.Tp i j y) (hz : 1 ≤ z) (hz' : z < S.g k) :
    ¬ S.Tp i k z := fun hTz => by
  obtain ⟨h1, h2, h3⟩ := (mem_As_iff H.h).1 hy
  obtain ⟨a, b, -⟩ := C_of_Tp H.h h1.1 ((two_le_n H.h).2 h2) hTy
  obtain ⟨a', b', -⟩ := C_of_Tp H.h.jk hz ((two_le_n H.h.jk).2 (H.Wki_low hz')) hTz
  have c1 : S.en i j y ∈ S.Cc k i := by
    refine mem_filter.2 ⟨a, fun hW => ?_⟩
    have : S.en i j y ∈ (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j)) :=
      mem_filter.2 ⟨a, hW, by rw [b]; exact h3⟩
    rw [L2_zero H.h H.gk] at this
    exact absurd this (notMem_empty _)
  have c2 : S.en i k z ∈ S.Cc j i := by
    refine mem_filter.2 ⟨a', fun hW => ?_⟩
    have := H.As_high a' hW
    omega
  rcases one_of_two (S := S) H.h with h0 | h0
  · rw [card_eq_zero.1 h0] at c1; exact absurd c1 (notMem_empty _)
  · rw [card_eq_zero.1 h0] at c2; exact absurd c2 (notMem_empty _)

/-- **(Z3)** -/
theorem Z3 (h1 : ¬ S.Tp i j 1) (h2 : ¬ S.Tp i k 1) : S.NRt i j k ≤ S.Zz i j k
    ∧ ((∃ x ∈ S.Ns i, x + 1 < S.ax i) → 2 + S.NRt i j k ≤ S.Zz i j k) := by
  classical
  have key : ∀ f : ℕ → ℤ, (∀ x ∈ S.Ns i, 0 ≤ f x ∧ (x + 1 < S.ax i → 2 ≤ f x)) →
      0 ≤ ∑ x ∈ S.Ns i, f x ∧ ((∃ x ∈ S.Ns i, x + 1 < S.ax i) → 2 ≤ ∑ x ∈ S.Ns i, f x) := by
    intro f hf
    refine ⟨sum_nonneg fun x hx => (hf x hx).1, fun ⟨x, hx, hx'⟩ => ?_⟩
    exact ((hf x hx).2 hx').trans (single_le_sum (f := f) (fun y hy => (hf y hy).1) hx)
  rcases one_of_two (S := S) H.h with h0 | h0
  · rw [H.Zz_b h0]
    have hbig : ∀ t ∈ S.Cc j i, 2 ≤ t k := fun t ht => by
      have hC := (mem_filter.1 ht).1
      have h3 := (mem_C.1 hC).2.2 k H.h.2.2.symm
      by_contra hlt
      have h4 := C_Tp H.h.jk hC
      rw [show t k = 1 by omega] at h4
      exact h2 h4
    have := key (fun x => S.Uc i k j (S.g k) x) fun x hx => by
      have hx' : x ∈ S.Ns i := hx
      have := Uc_big H.h.jk (S.g k) h0 hx' fun t ht _ => hbig t ht
      exact ⟨this.1, this.2.2⟩
    exact ⟨by linarith [this.1], fun hh => by linarith [this.2 hh]⟩
  · rw [H.Zz_a h0]
    have hbig : ∀ t ∈ S.Cc k i, 2 ≤ t j := fun t ht => by
      have hC := (mem_filter.1 ht).1
      have h3 := (mem_C.1 hC).2.2 j H.h.2.2
      by_contra hlt
      have h4 := C_Tp H.h hC
      rw [show t j = 1 by omega] at h4
      exact h1 h4
    have := key (fun x => S.Uc i j k (S.ax j) x) fun x hx => by
      have := Uc_big H.h (S.ax j) h0 hx fun t ht _ => hbig t ht
      exact ⟨this.1, this.2.2⟩
    exact ⟨by linarith [this.1], fun hh => by linarith [this.2 hh]⟩

theorem Z2N2 (hN : S.NL2 i j k) : 6 ≤ S.Zz i j k := by
  have := H.Z2
  have := H.NRt_8 hN
  linarith

theorem Z3N10 (h1 : ¬ S.Tp i j 1) (h2 : ¬ S.Tp i k 1) (hN : S.NL2 i j k)
    (hx : ∃ x ∈ S.Ns i, x + 1 < S.ax i) : 10 ≤ S.Zz i j k := by
  have := (H.Z3 h1 h2).2 hx
  have := H.NRt_8 hN
  linarith

/-- A tip `2 e_i` excludes R1 lines at height 1. -/
theorem sp_small (hs : S.sp i = 1) : ¬ S.Tp i j 1 ∧ ¬ S.Tp i k 1 := by
  have a := sp_Cc H.full H.h hs
  have b := sp_Cc H.full H.h.jk hs
  constructor
  · intro hT
    have h2 : 2 ≤ S.n i j 1 := (two_le_n H.h).2 (H.full j i H.h.1.symm)
    obtain ⟨c, d, -⟩ := C_of_Tp H.h le_rfl h2 hT
    have : S.en i j 1 ∈ S.Cc k i := by
      refine mem_filter.2 ⟨c, fun hW => ?_⟩
      have : S.en i j 1 ∈ (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j)) :=
        mem_filter.2 ⟨c, hW, by rw [d]; exact H.full j k H.h.2.2⟩
      rw [L2_zero H.h H.gk] at this
      exact absurd this (notMem_empty _)
    rw [a] at this
    exact absurd this (notMem_empty _)
  · intro hT
    have hgk := H.gk
    have h2 : 2 ≤ S.n i k 1 := (two_le_n H.h.jk).2 (H.full k i H.h.2.1.symm)
    obtain ⟨c, d, -⟩ := C_of_Tp H.h.jk le_rfl h2 hT
    have : S.en i k 1 ∈ S.Cc j i := by
      refine mem_filter.2 ⟨c, fun hW => ?_⟩
      have := H.As_high c hW
      omega
    rw [b] at this
    exact absurd this (notMem_empty _)

/-- **(Z0)** -/
theorem Z0 (hs : S.sp i = 1) : S.NRt i j k ≤ S.Zz i j k :=
  (H.Z3 (H.sp_small hs).1 (H.sp_small hs).2).1

/-- **(Z5)** -/
theorem Z5 (ht : S.tau i = 0) : 12 ≤ S.tp i + S.Zz i j k := by
  have hax := H.full.ax i
  have htp : S.tp i = 6 * (S.ax i : ℤ) := by
    rcases tp_cases H.full.ax i with ⟨h, -⟩ | ⟨-, h, -⟩
    · omega
    · exact h
  have hN := H.NRt_nonneg
  by_cases h3 : 3 ≤ S.ax i
  · have := H.Z2
    rw [htp]
    have : (3 : ℤ) ≤ S.ax i := by exact_mod_cast h3
    linarith
  · have h2 : S.ax i = 2 := by omega
    have hNs : S.Ns i = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨a, b⟩ := (mem_Ns_iff H.h.ij).1 hx
      have : x = 1 := by omega
      subst this
      exact b ⟨H.full i j H.h.1, H.full i k H.h.2.1⟩
    have hZ : S.NRt i j k ≤ S.Zz i j k := by
      rcases one_of_two (S := S) H.h with h0 | h0
      · rw [H.Zz_b h0, hNs, sum_empty, zero_add]
      · rw [H.Zz_a h0, hNs, sum_empty, zero_add]
    rw [htp, h2]
    push_cast
    linarith

end Cls11

end Wilf.Stair
