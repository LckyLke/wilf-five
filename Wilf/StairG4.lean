module

public import Wilf.StairG3

/-!
# Theorem G: Lemma S
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable {S : Stair} {i j k : Fin 3}

/-- The value of a point `x e_i` of the (B), (C) part: its two lines, and the (A) line of its
corner in the plane `k`. -/
noncomputable def Vx (S : Stair) (i j k : Fin 3) (x : ℕ) : ℤ :=
  S.wl j i k x + S.wl k i j x
    + ∑ t ∈ ((S.Cn k j).filter (fun t => ¬ S.W i k (t i))).filter (fun t => t i = x),
        S.wl i j k (t j)

theorem Si_eq (h : D3 i j k) (h0 : (S.Cc j i).card = 0) :
    S.Si i j k = ∑ x ∈ S.Ns i, S.Vx i j k x := by
  classical
  unfold Si Vx
  rw [sum_add_distrib (s := S.Ns i) (f := fun x => S.wl j i k x + S.wl k i j x)]
  have e1 : S.L1 i k j = 0 := by
    unfold L1
    have : (S.Cn j k).filter (fun t => ¬ S.W i j (t i)) = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      have : t ∈ S.Cc j i := mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
      rw [card_eq_zero.1 h0] at this
      exact absurd this (notMem_empty _)
    rw [this, sum_empty]
  have e2 : S.L1 i j k = ∑ x ∈ S.Ns i,
      ∑ t ∈ ((S.Cn k j).filter (fun t => ¬ S.W i k (t i))).filter (fun t => t i = x),
        S.wl i j k (t j) := by
    unfold L1
    refine (sum_fiberwise_of_maps_to (g := fun t : V => t i) (fun t ht => ?_) _).symm
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact (mem_Ns_iff h.ij).2 ⟨mem_Ico.1 (C_lt_ax h (mem_filter.1 h1).1), fun h3 => h2 h3.2⟩
  rw [e1, e2, add_zero]

/-- The (A) line of a corner of type `i`. -/
theorem line_corner (h : D3 i j k) {t : V} (ht : t ∈ S.Cn k j) :
    psi3 (S.fr i j (t j)) ≤ S.wl i j k (t j) := by
  have hC := (mem_filter.1 ht).1
  have := mem_Ico.1 (C_lt_ax h.ij hC)
  exact wl_Tp h this.1 this.2 (C_Tp h hC)

theorem corner_unique (h : D3 i j k) {t : V} (ht : t ∈ S.C k) :
    ((S.Cn k j).filter (fun t => ¬ S.W i k (t i))).filter (fun s => s i = t i) ⊆ {t} := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_filter.1 hs
  exact mem_singleton.2 (C_inj h (mem_filter.1 (mem_filter.1 h1).1).1 ht h2)

theorem n_eq_one (h : D3 i j k) {c : ℕ} (hc : c < S.ax j) (hW : ¬ S.W j i c) : S.n i j c = 1 := by
  have := S.n_pos h hc
  have := mt (two_le_n h).1 hW
  omega

/-- A point with a corner. -/
theorem Vx_corner (h : D3 i j k) {t : V} (ht : t ∈ S.Cc k i) :
    bB (t j + 1) + (if S.W j k (t j) then psi3 (S.fr i j (t j)) else 0) ≤ S.Vx i j k (t i) := by
  classical
  obtain ⟨hC, hW⟩ := mem_filter.1 ht
  have hx := mem_Ico.1 (C_lt_ax h hC)
  have hWj := W_of_C h hC
  have hl := C_line h.ij hC
  have hp := wpoint_B h.ij hx.1 hx.2 ((two_le_n h.ij).2 hWj) (n_eq_one h.rot' hx.2 hW)
    (C_Tp h.ij hC)
  rw [hl.1] at hp
  have e : S.wl k i j (t i) = S.wl k i j (t i) := rfl
  unfold Vx
  by_cases hj : S.W j k (t j)
  · rw [ite_eq_left hj]
    have htn : t ∈ S.Cn k j := mem_filter.2 ⟨hC, hj⟩
    have hs : ((S.Cn k j).filter (fun s => ¬ S.W i k (s i))).filter (fun s => s i = t i) = {t} :=
      Subset.antisymm (corner_unique h hC)
        (singleton_subset_iff.2 (mem_filter.2 ⟨mem_filter.2 ⟨htn, hW⟩, rfl⟩))
    rw [hs, sum_singleton]
    have := line_corner h htn
    linarith
  · rw [ite_eq_right hj]
    have hs : ((S.Cn k j).filter (fun s => ¬ S.W i k (s i))).filter (fun s => s i = t i) = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      have := mem_singleton.1 (corner_unique h hC hs)
      subst this
      exact hj (mem_filter.1 (mem_filter.1 (mem_filter.1 hs).1).1).2
    rw [hs, sum_empty]
    linarith

/-- A point without a corner in the plane `k`. -/
theorem Vx_none (h : D3 i j k) (h0 : (S.Cc j i).card = 0) {x : ℕ} (hx : x ∈ S.Ns i)
    (hn : ∀ t ∈ S.Cc k i, t i ≠ x) : 0 ≤ S.Vx i j k x ∧ (S.W i j x → 9 ≤ S.Vx i j k x) := by
  classical
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := (mem_Ns_iff h.ij).1 hx
  have hs : ((S.Cn k j).filter (fun s => ¬ S.W i k (s i))).filter (fun s => s i = x) = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact hn s (mem_filter.2 ⟨(mem_filter.1 h3).1, h4⟩) h2
  unfold Vx
  rw [hs, sum_empty, add_zero]
  by_cases hj : S.W i j x
  · have hk : ¬ S.W i k x := fun hk => hx3 ⟨hj, hk⟩
    have hn2 := (two_le_n h.ij).2 hj
    have hT : ¬ S.Tp j i x := fun hT => by
      obtain ⟨a, b, -⟩ := C_of_Tp h.ij hx1 hn2 hT
      exact hn _ (mem_filter.2 ⟨a, by rw [b]; exact hk⟩) b
    have := wpoint_B' h.ij hx2 hn2 (n_eq_one h.rot' hx2 hk) hT
    exact ⟨by linarith, fun _ => this⟩
  · refine ⟨?_, fun hj' => absurd hj' hj⟩
    by_cases hk : S.W i k x
    · have hn2 := (two_le_n h.jk.ij).2 hk
      have hT : ¬ S.Tp k i x := fun hT => by
        obtain ⟨a, b, -⟩ := C_of_Tp h.jk.ij hx1 hn2 hT
        have : S.en k i x ∈ S.Cc j i := mem_filter.2 ⟨a, by rw [b]; exact hj⟩
        rw [card_eq_zero.1 h0] at this
        exact absurd this (notMem_empty _)
      have := wpoint_B' h.jk.ij hx2 hn2 (n_eq_one h.ij hx2 hj) hT
      linarith
    · exact wpoint_C h.ij (n_eq_one h.ij hx2 hj) (n_eq_one h.jk.ij hx2 hk)

/-- A point whose corner (if any) has second coordinate at least 2. -/
theorem Vx_big (h : D3 i j k) (h0 : (S.Cc j i).card = 0) {x : ℕ} (hx : x ∈ S.Ns i)
    (hn : ∀ t ∈ S.Cc k i, t i = x → 2 ≤ t j) : 0 ≤ S.Vx i j k x ∧ (S.W i j x → 2 ≤ S.Vx i j k x) := by
  by_cases hex : ∃ t ∈ S.Cc k i, t i = x
  · obtain ⟨t, ht, rfl⟩ := hex
    have h1 := Vx_corner h ht
    have h2 := bB_big (n := t j + 1) (by have := hn t ht rfl; omega)
    have h3 := psi3_ge (S.fr i j (t j))
    have : 2 ≤ S.Vx i j k (t i) := by
      split at h1 <;> linarith
    exact ⟨by linarith, fun _ => this⟩
  · push Not at hex
    have := Vx_none h h0 hx hex
    exact ⟨this.1, fun hW => by have := this.2 hW; linarith⟩

/-- **Lemma S**, one plane. -/
theorem lemS_aux (hF : S.Full) (h : D3 i j k) (hg : ¬ (S.g j = 1 ∧ S.g k = 1))
    (h0 : (S.Cc j i).card = 0) : -2 ≤ S.Si i j k
      ∧ ((∀ t ∈ S.Cc k i, 2 ≤ t j) → 0 ≤ S.Si i j k) := by
  classical
  rw [Si_eq h h0]
  by_cases hall : ∀ t ∈ S.Cc k i, 2 ≤ t j
  · have : 0 ≤ ∑ x ∈ S.Ns i, S.Vx i j k x :=
      sum_nonneg fun x hx => (Vx_big h h0 hx fun t ht _ => hall t ht).1
    exact ⟨by linarith, fun _ => this⟩
  · refine ⟨?_, fun h' => absurd h' hall⟩
    push Not at hall
    obtain ⟨t, ht, ht1⟩ := hall
    obtain ⟨hC, hW⟩ := mem_filter.1 ht
    have htj : t j = 1 := by have := (mem_C.1 hC).2.2 j h.2.2; omega
    have hx := mem_Ico.1 (C_lt_ax h hC)
    have hmem : t i ∈ S.Ns i := (mem_Ns_iff h.ij).2 ⟨hx, fun h3 => hW h3.2⟩
    have hother : ∀ x ∈ (S.Ns i).erase (t i), 0 ≤ S.Vx i j k x
        ∧ (S.W i j x → 2 ≤ S.Vx i j k x) := by
      intro x hx'
      obtain ⟨h1, h2⟩ := mem_erase.1 hx'
      refine Vx_big h h0 h2 fun s hs hsx => ?_
      by_contra hlt
      have hsC := (mem_filter.1 hs).1
      have : s j = t j := by have := (mem_C.1 hsC).2.2 j h.2.2; omega
      have := C_inj h.ij hsC hC this
      rw [this] at hsx
      exact h1 hsx.symm
    have hv := Vx_corner h ht
    have hWj : S.W j k (t j) := by rw [htj]; exact hF j k h.2.2
    rw [ite_eq_left hWj, htj, bB_two] at hv
    rw [← add_sum_erase _ _ hmem]
    have hnn : 0 ≤ ∑ x ∈ (S.Ns i).erase (t i), S.Vx i j k x := sum_nonneg fun x hx => (hother x hx).1
    by_cases hf : S.fr i j 1 = 2
    · -- the previous axis point is a (B) point
      rw [hf, psi3_vals.2.2] at hv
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
      have h7 := single_le_sum (f := fun x => S.Vx i j k x) (fun x hx => (hother x hx).1) hmem'
      linarith
    · have := psi3_ge' hf
      linarith

theorem Si_symm (_h : D3 i j k) : S.Si i j k = S.Si i k j := by
  unfold Si
  have : ∑ x ∈ S.Ns i, (S.wl j i k x + S.wl k i j x) = ∑ x ∈ S.Ns i, (S.wl k i j x + S.wl j i k x) :=
    sum_congr rfl fun x _ => add_comm _ _
  rw [this]; ring

/-- **Lemma S**. -/
theorem lemS (hF : S.Full) (h : D3 i j k) (hg : ¬ (S.g j = 1 ∧ S.g k = 1)) :
    -2 ≤ S.Si i j k ∧ ((∀ t ∈ S.Cc k i, 2 ≤ t j) → (∀ t ∈ S.Cc j i, 2 ≤ t k) → 0 ≤ S.Si i j k) := by
  rcases one_of_two (S := S) h with h0 | h0
  · rw [Si_symm h]
    have := lemS_aux hF h.jk (fun hc => hg ⟨hc.2, hc.1⟩) h0
    exact ⟨this.1, fun _ h2 => this.2 h2⟩
  · have := lemS_aux hF h hg h0
    exact ⟨this.1, fun h1 _ => this.2 h1⟩

end Wilf.Stair
