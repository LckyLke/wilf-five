module

public import Wilf.StairBalance

/-!
# Labels of lines by maximal elements

For a maximal element `t` and a direction `i` the line in direction `i` through `t` is labelled by
one of the (at most two) lines in the coordinate planes with the same end coordinate, by the axis,
or by `g`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf

theorem d3_cases {i j k : Fin 3} (h : D3 i j k) : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1) := by
  unfold D3 at h; revert i j k; decide

namespace Stair

variable (S : Stair) {i j k : Fin 3}

def La (t : V) (i : Fin 3) : Prop := 1 ≤ t (i + 1) ∧ S.n i (i + 1) (t (i + 1)) = t i + 1

def Lb (t : V) (i : Fin 3) : Prop :=
  ¬ S.La t i ∧ 1 ≤ t (i + 2) ∧ S.n i (i + 2) (t (i + 2)) = t i + 1

def Lg (t : V) (i : Fin 3) : Prop := ¬ S.La t i ∧ ¬ S.Lb t i ∧ ¬ (t (i + 1) = 0 ∧ t (i + 2) = 0)

def Own (t : V) (i j : Fin 3) : Prop := (j = i + 1 ∧ S.La t i) ∨ (j = i + 2 ∧ S.Lb t i)

def Real (i j : Fin 3) (c : ℕ) : Prop := ∃ t ∈ S.mx, t j = c ∧ S.Own t i j

def R1 (i j : Fin 3) (c : ℕ) : Prop := pt i j (S.n i j c - 1) c 0 ∈ S.mx

open Classical in
/-- The number of maximal elements with label `g` in direction `k`. -/
noncomputable def gam (k : Fin 3) : ℕ := (S.mx.filter (S.Lg · k)).card

theorem Own.spec {S : Stair} {t : V} (h : S.Own t i j) : 1 ≤ t j ∧ S.n i j (t j) = t i + 1 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact h
  · exact h.2

/-- Maximality in coordinates, for a vector that is not given by `pt`. -/
theorem mx_ln (h : D3 i j k) {t : V} (ht : t ∈ S.mx) : S.ln i j (t j) (t k) = t i + 1 := by
  rw [eq_pt h t] at ht
  exact ((S.mx_iff h).1 ht).1

theorem mx_mem {t : V} (ht : t ∈ S.mx) : t ∈ S.T := (S.mem_mx.1 ht).1

theorem mx_eq {t s : V} (ht : t ∈ S.mx) (hs : s ∈ S.mx) (hle : t ≤ s) : t = s :=
  ((S.mem_mx.1 ht).2 s (S.mx_mem hs) hle).symm

/-- Two maximal elements that agree in two coordinates are equal. -/
theorem mx_eq_of (h : D3 i j k) {t s : V} (ht : t ∈ S.mx) (hs : s ∈ S.mx) (hi : t i = s i)
    (hj : t j = s j) : t = s := by
  rcases le_total (t k) (s k) with hk | hk
  · exact S.mx_eq ht hs ((le3 h).2 ⟨hi.le, hj.le, hk⟩)
  · exact (S.mx_eq hs ht ((le3 h).2 ⟨hi.ge, hj.ge, hk⟩)).symm

/-- (6a) -/
theorem real_of_R1 (h : D3 i j k) {c : ℕ} (hc1 : 1 ≤ c) (hc : c < S.ax j) (hr : S.R1 i j c) :
    S.Real i j c := by
  have hn := S.n_pos h hc
  refine ⟨_, hr, pt_j h _ _ _, ?_⟩
  rcases d3_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨rfl, ?_, ?_⟩
    · rw [pt_j h]; exact hc1
    · rw [pt_j h, pt_i h]; omega
  · refine Or.inr ⟨rfl, ?_, ?_, ?_⟩
    · rintro ⟨h1, -⟩
      rw [pt_k h] at h1
      omega
    · rw [pt_j h]; exact hc1
    · rw [pt_j h, pt_i h]; omega

/-- The owner of a line that is not `R1` has a positive third coordinate. -/
theorem owner_pos (h : D3 i j k) {c : ℕ} {t : V} (ht : t ∈ S.mx) (htj : t j = c)
    (ho : S.Own t i j) (hr : ¬ S.R1 i j c) : 1 ≤ t k := by
  by_contra h0
  apply hr
  have h1 := ho.spec.2
  rw [htj] at h1
  unfold R1
  have : pt i j (S.n i j c - 1) c 0 = t := by
    apply ext3 h
    · rw [pt_i h]; omega
    · rw [pt_j h, htj]
    · rw [pt_k h]; omega
  rw [this]
  exact ht

/-- (6c) -/
theorem R1_of_len_one (h : D3 i j k) {c : ℕ} (hre : S.Real i j c) (hr : ¬ S.R1 i j c)
    (hn : S.n i j c = 1) : S.R1 k j c ∧ 2 ≤ S.n k j c ∧ S.xi k j c = 0 := by
  obtain ⟨t, ht, htj, ho⟩ := hre
  have hk := S.owner_pos h ht htj ho hr
  have h1 := ho.spec.2
  rw [htj, hn] at h1
  have hti : t i = 0 := by omega
  have h2 : S.n k j c = t k + 1 := by
    have := S.mx_ln h.jk.rot'.ij ht
    have h3 := S.mx_ln (i := k) (j := j) (k := i) h.rot'.jk ht
    rw [hti, htj] at h3
    exact h3
  refine ⟨?_, by omega, ?_⟩
  · unfold R1
    have : pt k j (S.n k j c - 1) c 0 = t := by
      have hD : D3 k j i := h.rot'.jk
      apply ext3 hD
      · rw [pt_i hD]; omega
      · rw [pt_j hD, htj]
      · rw [pt_k hD, hti]
    rw [this]; exact ht
  · have hD : D3 k j i := h.rot'.jk
    by_contra h0
    have h3 : pt k j 0 c 1 ∈ S.T := (S.lt_ln hD).1 (show 0 < S.xi k j c by omega)
    have e : pt k j 0 c 1 = pt i j 1 c 0 := by
      apply ext3 h
      · rw [pt_k hD, pt_i h]
      · rw [pt_j hD, pt_j h]
      · rw [pt_i hD, pt_k h]
    rw [e] at h3
    have h4 : 1 < S.n i j c := (S.lt_ln h).2 h3
    omega

/-- (6d) -/
theorem xi_eq_of_real (h : D3 i j k) {c : ℕ} (hre : S.Real i j c) (hr : ¬ S.R1 i j c) :
    S.xi i j c = S.n i j c := by
  obtain ⟨t, ht, htj, ho⟩ := hre
  have hk := S.owner_pos h ht htj ho hr
  have h1 := ho.spec.2
  rw [htj] at h1
  refine le_antisymm (S.xi_le_n h c) ?_
  have h2 : pt i j (t i) c 1 ∈ S.T := by
    refine S.down (S.mx_mem ht) ((le3 h).2 ⟨?_, ?_, ?_⟩)
    · rw [pt_i h]
    · rw [pt_j h, htj]
    · rw [pt_k h]; exact hk
  have h3 : t i < S.xi i j c := (S.lt_ln h).2 h2
  omega

/-- A direction without line labels is blocked by `g`. -/
theorem lg_aux (h : D3 i j k) {t : V} (ht : t ∈ S.mx) (hj : t j ≠ 0 → S.n k j (t j) ≠ t k + 1)
    (hi : t i ≠ 0 → S.n k i (t i) ≠ t k + 1) (h0 : ¬ (t i = 0 ∧ t j = 0)) :
    t k + 1 = S.g k ∧ S.g i ≤ t i ∧ S.g j ≤ t j := by
  have hT := S.mx_mem ht
  have hTp := hT
  rw [eq_pt h t] at hTp
  have hblock : pt i j (t i) (t j) (t k + 1) ∉ S.T := by
    intro hm
    have h1 := ((S.mem_mx.1 ht).2 _ hm ((le3 h).2
      ⟨by rw [pt_i h], by rw [pt_j h], by rw [pt_k h]; omega⟩))
    have := congrFun h1 k
    rw [pt_k h] at this
    omega
  have hD : D3 k j i := h.rot'.jk
  have hD' : D3 k i j := h.rot'
  -- the projections of `t + e_k`
  have key : ∀ {a b : Fin 3}, D3 a b k → t b ≠ 0 → S.n k b (t b) ≠ t k + 1 →
      pt a b 0 (t b) (t k + 1) ∈ S.T := by
    intro a b hab hb hne
    have hE : D3 k b a := hab.rot'.jk
    have h1 : pt k b (t k) (t b) 0 ∈ S.T := by
      refine S.down hT ((le3 hE).2 ⟨?_, ?_, ?_⟩)
      · rw [pt_i hE]
      · rw [pt_j hE]
      · rw [pt_k hE]; exact Nat.zero_le _
    have h2 : t k < S.n k b (t b) := (S.lt_ln hE).2 h1
    have h3 : pt k b (t k + 1) (t b) 0 ∈ S.T := (S.lt_ln hE).1 (show _ < S.n k b (t b) by omega)
    have e : pt k b (t k + 1) (t b) 0 = pt a b 0 (t b) (t k + 1) := by
      apply ext3 hab
      · rw [pt_k hE, pt_i hab]
      · rw [pt_j hE, pt_j hab]
      · rw [pt_i hE, pt_k hab]
    rw [← e]; exact h3
  have hzero : pt i j 0 0 (t k + 1) ∈ S.T := by
    by_cases hj0 : t j = 0
    · have hi0 : t i ≠ 0 := fun h' => h0 ⟨h', hj0⟩
      have := key (a := j) (b := i) h.ij hi0 (hi hi0)
      rw [← pt_ij h] at this
      exact S.mono h this (Nat.zero_le _) le_rfl le_rfl
    · exact S.mono h (key (a := i) (b := j) h hj0 (hj hj0)) le_rfl (Nat.zero_le _) le_rfl
  have p1 : pt i j (t i) 0 (t k + 1) ∈ S.T := by
    by_cases hi0 : t i = 0
    · rw [hi0]; exact hzero
    · have := key (a := j) (b := i) h.ij hi0 (hi hi0)
      rwa [← pt_ij h] at this
  have p2 : pt i j 0 (t j) (t k + 1) ∈ S.T := by
    by_cases hj0 : t j = 0
    · rw [hj0]; exact hzero
    · exact key (a := i) (b := j) h hj0 (hj hj0)
  have p3 : pt i j (t i) (t j) 0 ∈ S.T := S.mono h hTp le_rfl le_rfl (Nat.zero_le _)
  rw [S.mem_iff h] at hblock
  have hg : S.g i ≤ t i ∧ S.g j ≤ t j ∧ S.g k ≤ t k + 1 := by
    by_contra hcon
    exact hblock ⟨p3, p1, p2, hcon⟩
  have hk : ¬ (S.g i ≤ t i ∧ S.g j ≤ t j ∧ S.g k ≤ t k) := by
    rw [S.mem_iff h] at hTp
    exact hTp.2.2.2
  refine ⟨?_, hg.1, hg.2.1⟩
  by_contra hne
  exact hk ⟨hg.1, hg.2.1, by omega⟩

/-- (3b) -/
theorem lg_spec (h : D3 i j k) {t : V} (ht : t ∈ S.mx) (hl : S.Lg t k) :
    t k + 1 = S.g k ∧ S.g i ≤ t i ∧ S.g j ≤ t j := by
  obtain ⟨ha, hb, h0⟩ := hl
  have hA : t (k + 1) ≠ 0 → S.n k (k + 1) (t (k + 1)) ≠ t k + 1 := fun h1 h2 =>
    ha ⟨Nat.one_le_iff_ne_zero.2 h1, h2⟩
  have hB : t (k + 2) ≠ 0 → S.n k (k + 2) (t (k + 2)) ≠ t k + 1 := fun h1 h2 =>
    hb ⟨ha, Nat.one_le_iff_ne_zero.2 h1, h2⟩
  rcases d3_cases h.rot' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.lg_aux h ht hB hA h0
  · exact S.lg_aux h ht hA hB fun h' => h0 ⟨h'.2, h'.1⟩

/-! ## Lemma 2 -/

open Classical in
/-- Sum over the maximal elements that own a line of the family `(i, j)`. -/
theorem sum_own_le (h : D3 i j k) :
    ∑ t ∈ S.mx.filter (fun t => S.Own t i j), (t i + 1)
      ≤ ∑ c ∈ Ico 1 (S.ax j), (if S.Real i j c then S.n i j c else 0) := by
  have hinj : Set.InjOn (fun t : V => t j) (S.mx.filter (fun t => S.Own t i j)) := by
    intro t ht s hs hts
    obtain ⟨ht1, ht2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨hs1, hs2⟩ := mem_filter.1 (mem_coe.1 hs)
    have a := ht2.spec.2
    have b := hs2.spec.2
    simp only at hts
    rw [hts] at a
    exact S.mx_eq_of h ht1 hs1 (by omega) hts
  have himg : (S.mx.filter (fun t => S.Own t i j)).image (fun t : V => t j) ⊆ Ico 1 (S.ax j) := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    exact mem_Ico.2 ⟨ht2.spec.1, S.coord_lt_ax (S.mx_mem ht1) j⟩
  calc ∑ t ∈ S.mx.filter (fun t => S.Own t i j), (t i + 1)
      = ∑ t ∈ S.mx.filter (fun t => S.Own t i j), (if S.Real i j (t j) then S.n i j (t j) else 0) := by
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
        rw [ite_eq_left ⟨t, ht1, rfl, ht2⟩, ht2.spec.2]
    _ = ∑ c ∈ (S.mx.filter (fun t => S.Own t i j)).image (fun t : V => t j),
          (if S.Real i j c then S.n i j c else 0) :=
        (sum_image (f := fun c => if S.Real i j c then S.n i j c else 0) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset himg

open Classical in
/-- Sum over the maximal elements on an axis: there is at most one. -/
theorem sum_tip_le (i : Fin 3) :
    ∑ t ∈ S.mx.filter (fun t => t (i + 1) = 0 ∧ t (i + 2) = 0), (t i + 1) ≤ S.ax i := by
  have h := d3c i
  have hc : (S.mx.filter (fun t => t (i + 1) = 0 ∧ t (i + 2) = 0)).card ≤ 1 := by
    rw [card_le_one]
    intro t ht s hs
    obtain ⟨ht1, ht2, ht3⟩ := mem_filter.1 ht
    obtain ⟨hs1, hs2, hs3⟩ := mem_filter.1 hs
    exact S.mx_eq_of h.rot ht1 hs1 (ht2.trans hs2.symm) (ht3.trans hs3.symm)
  rcases Finset.card_le_one_iff_subset_singleton.1 hc with ⟨t, ht⟩
  rcases (S.mx.filter (fun t => t (i + 1) = 0 ∧ t (i + 2) = 0)).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · rw [he, sum_empty]; exact Nat.zero_le _
  · have hst : s = t := mem_singleton.1 (ht hs)
    have heq : S.mx.filter (fun t => t (i + 1) = 0 ∧ t (i + 2) = 0) = {t} :=
      Subset.antisymm ht (singleton_subset_iff.2 (hst ▸ hs))
    rw [heq, sum_singleton]
    exact S.coord_lt_ax (S.mx_mem (mem_filter.1 (hst ▸ hs)).1) i

open Classical in
theorem sum_lg (k : Fin 3) :
    ∑ t ∈ S.mx.filter (S.Lg · k), (t k + 1) = S.gam k * S.g k := by
  have : ∀ t ∈ S.mx.filter (S.Lg · k), t k + 1 = S.g k := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact (S.lg_spec (d3c k).rot h1 h2).1
  rw [sum_congr rfl this, sum_const, smul_eq_mul, gam]

theorem own_a {S : Stair} {t : V} (h : S.La t i) : S.Own t i (i + 1) := Or.inl ⟨rfl, h⟩
theorem own_b {S : Stair} {t : V} (h : S.Lb t i) : S.Own t i (i + 2) := Or.inr ⟨rfl, h⟩

theorem fin3_shift (F : Fin 3 → ℕ) : ∑ i, F (i + 1) = ∑ i, F i := by
  simp only [Fin.sum_univ_three]
  have : (0 : Fin 3) + 1 = 1 ∧ (1 : Fin 3) + 1 = 2 ∧ (2 : Fin 3) + 1 = 0 := by decide
  obtain ⟨b1, b2, b3⟩ := this
  rw [b1, b2, b3]; omega

theorem fin3_shift2 (F : Fin 3 → ℕ) : ∑ i, F (i + 2) = ∑ i, F i := by
  simp only [Fin.sum_univ_three]
  have : (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 2 = 1 := by decide
  obtain ⟨b1, b2, b3⟩ := this
  rw [b1, b2, b3]; omega

theorem f12 (i : Fin 3) : i + 1 + 2 = i := by revert i; decide
theorem f21 (i : Fin 3) : i + 2 + 1 = i := by revert i; decide

/-- The total length of all lines. -/
theorem sum_len : ∑ j, ∑ c ∈ Ico 1 (S.ax j), (S.n (j + 1) j c + S.n (j + 2) j c)
    + 2 + 2 * S.inn.card = 2 * S.T.card := by
  have hT := S.card_T
  have e : ∀ j : Fin 3, ∑ c ∈ Ico 1 (S.ax j), (S.n (j + 1) j c + S.n (j + 2) j c)
      = (S.pl (j + 2)).card + (S.pl (j + 1)).card + 2 * (S.ax j - 1) := by
    intro j
    rw [S.card_pl (d3a j), S.card_pl (d3b j), ← sum_add_distrib]
    have : ∀ c ∈ Ico 1 (S.ax j), S.n (j + 1) j c + S.n (j + 2) j c
        = (S.n (j + 1) j c - 1 + (S.n (j + 2) j c - 1)) + 2 := by
      intro c hc
      have hc' := (mem_Ico.1 hc).2
      have := S.n_pos (d3a j) hc'
      have := S.n_pos (d3b j) hc'
      omega
    rw [sum_congr rfl this, sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul, Nat.mul_comm]
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib,
    fin3_shift2 (fun k => (S.pl k).card), fin3_shift (fun k => (S.pl k).card), ← mul_sum, hT]
  omega

/-! ## The pairing (G) for the directions with `g k = 1` -/

theorem lg_ne (h : D3 i j k) {t : V} (hl : S.Lg t k) (hj : 1 ≤ t j) : S.n k j (t j) ≠ t k + 1 := by
  obtain ⟨ha, hb, -⟩ := hl
  rcases d3_cases h.rot' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fun h2 => hb ⟨ha, hj, h2⟩
  · exact fun h2 => ha ⟨hj, h2⟩

/-! ## The interior (J) -/

open Classical in
/-- Maximal elements with label `g` in direction `k`. -/
noncomputable def mg (k : Fin 3) : Finset V := S.mx.filter (S.Lg · k)

theorem card_mg (k : Fin 3) : (S.mg k).card = S.gam k := rfl

theorem mem_mg {t : V} : t ∈ S.mg k ↔ t ∈ S.mx ∧ S.Lg t k := by
  classical
  simp [mg]

/-- Pairs `(t, t')` of elements with label `g` in direction `k` with `t' i ≤ t i`. -/
def pairs (i : Fin 3) (A : Finset V) : Finset (V × V) := (A ×ˢ A).filter fun p => p.2 i ≤ p.1 i

theorem card_pairs (i : Fin 3) (A : Finset V) :
    A.card * A.card + A.card ≤ 2 * (pairs i A).card := by
  classical
  set P := pairs i A with hP
  set P' := (A ×ˢ A).filter fun p => p.1 i ≤ p.2 i with hP'
  have hsw : P.card = P'.card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h3, h4⟩ := mem_product.1 h1
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h4, h3⟩, h2⟩)
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h3, h4⟩ := mem_product.1 h1
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h4, h3⟩, h2⟩)
    · intro p _; exact Prod.swap_swap p
    · intro p _; exact Prod.swap_swap p
  have hun : P ∪ P' = A ×ˢ A := by
    ext p
    simp only [hP, hP', pairs, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_total (p.2 i) (p.1 i) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hin : A.diag ⊆ P ∩ P' := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_diag.1 hp
    have hm : p ∈ A ×ˢ A := mem_product.2 ⟨h1, h2 ▸ h1⟩
    exact mem_inter.2 ⟨mem_filter.2 ⟨hm, by rw [h2]⟩, mem_filter.2 ⟨hm, by rw [h2]⟩⟩
  have h1 := card_union_add_card_inter P P'
  have h2 := card_le_card hin
  rw [hun, card_product] at h1
  rw [diag_card] at h2
  omega

open Classical in
/-- The grid of interior points below the elements with label `g` in direction `k`. -/
noncomputable def grid (i j k : Fin 3) : Finset V :=
  (pairs i (S.mg k) ×ˢ Ico 1 (S.g k)).image fun p => pt i j (p.1.2 i) (p.1.1 j) p.2

theorem mem_grid (h : D3 i j k) {v : V} (hv : v ∈ S.grid i j k) :
    v ∈ S.inn ∧ v k < S.g k ∧ S.g i ≤ v i ∧ S.g j ≤ v j ∧ ∃ t ∈ S.mg k, v ≤ t := by
  classical
  obtain ⟨⟨⟨t, s⟩, z⟩, hp, rfl⟩ := mem_image.1 hv
  obtain ⟨hp1, hp2⟩ := mem_product.1 hp
  obtain ⟨hp3, hp4⟩ := mem_filter.1 hp1
  obtain ⟨ht, hs⟩ := mem_product.1 hp3
  simp only at hp2 hp4 ht hs ⊢
  obtain ⟨hz1, hz2⟩ := mem_Ico.1 hp2
  obtain ⟨ht1, ht2⟩ := S.mem_mg.1 ht
  obtain ⟨hs1, hs2⟩ := S.mem_mg.1 hs
  obtain ⟨a1, a2, a3⟩ := S.lg_spec h ht1 ht2
  obtain ⟨b1, b2, b3⟩ := S.lg_spec h hs1 hs2
  have gi := S.gpos i
  have gj := S.gpos j
  have hle : pt i j (s i) (t j) z ≤ t := by
    rw [le3 h, pt_i h, pt_j h, pt_k h]
    exact ⟨hp4, le_rfl, by omega⟩
  refine ⟨mem_filter.2 ⟨S.down (S.mx_mem ht1) hle, fun l => ?_⟩, ?_, ?_, ?_, t, ht, hle⟩
  · rcases h.all l with rfl | rfl | rfl
    · rw [pt_i h]; omega
    · rw [pt_j h]; omega
    · rw [pt_k h]; exact hz1
  · rw [pt_k h]; exact hz2
  · rw [pt_i h]; exact b2
  · rw [pt_j h]; exact a3

theorem card_grid (h : D3 i j k) :
    (S.grid i j k).card = (pairs i (S.mg k)).card * (S.g k - 1) := by
  classical
  unfold grid
  rw [card_image_of_injOn, card_product, Nat.card_Ico]
  rintro ⟨⟨t, s⟩, z⟩ hp ⟨⟨t', s'⟩, z'⟩ hp' he
  obtain ⟨hp1, -⟩ := mem_product.1 (mem_coe.1 hp)
  obtain ⟨hp1', -⟩ := mem_product.1 (mem_coe.1 hp')
  obtain ⟨ht, hs⟩ := mem_product.1 (mem_filter.1 hp1).1
  obtain ⟨ht', hs'⟩ := mem_product.1 (mem_filter.1 hp1').1
  simp only at ht hs ht' hs' he
  have e1 := congrFun he i
  have e2 := congrFun he j
  have e3 := congrFun he k
  rw [pt_i h, pt_i h] at e1
  rw [pt_j h, pt_j h] at e2
  rw [pt_k h, pt_k h] at e3
  obtain ⟨ht1, ht2⟩ := S.mem_mg.1 ht
  obtain ⟨hs1, hs2⟩ := S.mem_mg.1 hs
  obtain ⟨ht1', ht2'⟩ := S.mem_mg.1 ht'
  obtain ⟨hs1', hs2'⟩ := S.mem_mg.1 hs'
  have a := (S.lg_spec h ht1 ht2).1
  have b := (S.lg_spec h hs1 hs2).1
  have a' := (S.lg_spec h ht1' ht2').1
  have b' := (S.lg_spec h hs1' hs2').1
  have hts : t = t' := S.mx_eq_of h.rot ht1 ht1' e2 (by omega)
  have hss : s = s' := S.mx_eq_of h.jk hs1 hs1' e1 (by omega)
  rw [hts, hss, e3]

theorem in1_le : ∑ k, (S.in1 k).card ≤ 2 * S.inn.card + 1 := by
  classical
  have e : ∀ k : Fin 3, (S.in1 k).card = ∑ u ∈ S.inn, (if u k = 1 then 1 else 0) := by
    intro k
    rw [← card_filter]
    congr 1
    ext u
    simp only [in1, inn, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, fun l => ?_⟩, h2⟩
      by_cases hl : l = k
      · rw [hl, h2]
      · exact h3 l hl
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h3, fun l _ => h2 l⟩
  rw [sum_congr rfl fun k _ => e k, sum_comm]
  have h1 : ∀ u ∈ S.inn, ∑ k : Fin 3, (if u k = 1 then 1 else 0)
      ≤ 2 + (if u = (fun _ => 1 : V) then 1 else 0) := by
    intro u _
    have hu : u = (fun _ => 1 : V) ↔ u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 1 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨a, b, c⟩; funext l; fin_cases l <;> assumption
    rw [Fin.sum_univ_three, if_congr hu rfl rfl]
    by_cases a : u 0 = 1 <;> by_cases b : u 1 = 1 <;> by_cases c : u 2 = 1 <;> simp [a, b, c]
  refine le_trans (sum_le_sum h1) ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
  refine Nat.add_le_add_left ?_ _
  rw [← card_filter]
  rw [card_le_one]
  intro a ha b hb
  rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]

end Stair
end Wilf
