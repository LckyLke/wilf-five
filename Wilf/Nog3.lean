module

public import Wilf.Nog2

/-!
# Staircases without a full-support minimal non-member: the interior
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable (S : Stair) {i j k : Fin 3}

/-- Interior maximal elements. -/
def mi : Finset V := S.inn.filter fun u => u ∈ S.mx

/-- Lines of the family `(i, j)` that reach the interior. -/
def Ls (i j : Fin 3) : Finset ℕ := (Ico 1 (S.ax j)).filter fun c => pt i j 1 c 1 ∈ S.T

variable {S}

theorem mem_mi {t : V} : t ∈ S.mi ↔ t ∈ S.mx ∧ ∀ l, 1 ≤ t l := by
  unfold mi inn
  rw [mem_filter, mem_filter]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨(S.mem_mx.1 h1).1, h2⟩, h1⟩

theorem fiber_le (i : Fin 3) (B : Finset V) (Y : Finset V) (f : V → ℕ)
    (hB : ∀ u ∈ B, S.tv i u ∈ Y)
    (hf : ∀ t ∈ Y, (B.filter fun u => S.tv i u = t).card ≤ f t) : B.card ≤ ∑ t ∈ Y, f t := by
  classical
  rw [card_eq_sum_card_fiberwise (f := S.tv i) (t := Y) fun u hu => hB u hu]
  exact sum_le_sum hf

/-- Part (a): line ends in the interior. -/
theorem count_int (h : D3 i j k) : (S.inn.filter fun u => S.tv i u ∈ S.mx).card
    + ((S.Np i).filter fun u => S.tv i u ∈ S.mx).card ≤ ∑ t ∈ S.mi, (t i + 1) := by
  classical
  have hdis : Disjoint (S.inn.filter fun u => S.tv i u ∈ S.mx)
      ((S.Np i).filter fun u => S.tv i u ∈ S.mx) := by
    rw [disjoint_left]
    intro u hu hv
    have h1 := (mem_filter.1 (mem_filter.1 hu).1).2 i
    have h2 := (mem_filter.1 (mem_filter.1 (mem_filter.1 hv).1).1).2.1
    omega
  rw [← card_union_of_disjoint hdis]
  refine fiber_le (S := S) i _ _ _ (fun u hu => ?_) fun t ht => ?_
  · rcases mem_union.1 hu with hu | hu
    · obtain ⟨h1, h2⟩ := mem_filter.1 hu
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact mem_mi.2 ⟨h2, fun l => (h4 l).trans ((S.tv_mem h3 i).2 l)⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hu
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      obtain ⟨h5, h6, h7⟩ := mem_filter.1 h3
      refine mem_mi.2 ⟨h2, fun l => ?_⟩
      by_cases hl : l = i
      · subst hl
        by_contra h0
        have hz : S.tv l u l = 0 := by omega
        have he := S.tv_end u l
        rw [hz] at he
        have : Function.update (S.tv l u) l (0 + 1) = Function.update u l 1 := by
          funext q
          by_cases hq : q = l
          · subst hq; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hq, Function.update_of_ne hq, S.tv_ne hq]
        rw [this] at he
        exact he h4
      · rw [S.tv_ne hl]; exact h7 l hl
  · rw [← card_range (t i + 1)]
    refine card_le_card_of_injOn (fun u => u i) ?_ ?_
    · intro u hu
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hu)
      have huT : u ∈ S.T := by
        rcases mem_union.1 h1 with h1 | h1
        · exact (mem_filter.1 (mem_filter.1 h1).1).1
        · exact (mem_filter.1 (mem_filter.1 (mem_filter.1 h1).1).1).1
      have := S.le_tv huT i
      rw [h2] at this
      exact mem_coe.2 (mem_range.2 (by simp only; omega))
    · intro u hu v hv he
      have e1 := (mem_filter.1 (mem_coe.1 hu)).2
      have e2 := (mem_filter.1 (mem_coe.1 hv)).2
      apply ext3 h he
      · rw [← S.tv_ne h.1.symm u, ← S.tv_ne h.1.symm v, e1, e2]
      · rw [← S.tv_ne h.2.1.symm u, ← S.tv_ne h.2.1.symm v, e1, e2]

/-- Part (b): lines of points that are not free and that end in a corner. -/
theorem count_pl (h : D3 i j k) : ((S.Np k).filter fun u => S.tv i u ∈ S.mx).card
    ≤ ∑ t ∈ S.Cn k j, (S.xi i j (t j) - 1) := by
  classical
  refine fiber_le (S := S) i _ _ _ (fun u hu => ?_) fun t ht => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hu
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    obtain ⟨h5, h6, h7⟩ := mem_filter.1 h3
    refine mem_filter.2 ⟨mem_C.2 ⟨h2, ?_, fun l hl => (h7 l hl).trans ((S.tv_mem h5 i).2 l)⟩, ?_⟩
    · rw [S.tv_ne h.2.1.symm]; exact h6
    · rw [S.tv_ne h.1.symm]
      rw [upd_pt_k h] at h4
      have : pt i j 0 (u j) 1 ∈ S.T := S.mono h h4 (Nat.zero_le _) le_rfl le_rfl
      rw [pt_ij h, pt_jk h.ij] at this
      exact this
  · rw [← Nat.card_Ico]
    refine card_le_card_of_injOn (fun u => u i) ?_ ?_
    · intro u hu
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hu)
      obtain ⟨h3, -⟩ := mem_filter.1 h1
      obtain ⟨h4, h5⟩ := mem_filter.1 h3
      obtain ⟨h6, h7, h8⟩ := mem_filter.1 h4
      refine mem_coe.2 (mem_Ico.2 ⟨h8 i h.2.1, ?_⟩)
      have : u j = t j := by rw [← h2, S.tv_ne h.1.symm]
      show u i < S.ln i j (t j) 1
      rw [S.lt_ln h, ← this, ← upd_pt_k h]
      exact h5
    · intro u hu v hv he
      obtain ⟨h1, e1⟩ := mem_filter.1 (mem_coe.1 hu)
      obtain ⟨h2, e2⟩ := mem_filter.1 (mem_coe.1 hv)
      apply ext3 h he
      · rw [← S.tv_ne h.1.symm u, ← S.tv_ne h.1.symm v, e1, e2]
      · rw [← S.tv_ne h.2.1.symm u, ← S.tv_ne h.2.1.symm v, e1, e2]

theorem xi_two (h : D3 i j k) {c : ℕ} (hc : c ∈ S.Ls i j) : 2 ≤ S.xi i j c :=
  (S.lt_ln h).2 (mem_filter.1 hc).2

/-- The sum over the interior lines. -/
theorem sum_Ls (h : D3 i j k) : ∑ c ∈ S.Ls i j, S.xi i j c = (S.in1 k).card + (S.Ls i j).card := by
  have e1 : (S.in1 k).card = ∑ c ∈ S.Ls i j, (S.xi i j c - 1) := by
    rw [S.card_in1 h]
    symm
    refine sum_subset (filter_subset _ _) fun c hc hn => ?_
    by_contra h0
    apply hn
    refine mem_filter.2 ⟨hc, (S.lt_ln h).1 ?_⟩
    unfold xi at h0
    omega
  rw [e1, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  have := xi_two h hc
  omega

theorem NoG.Cn_Ls (hN : S.NoG) (h : D3 i j k) (hik : S.W i k 1) {t : V} (ht : t ∈ S.Cn k j) :
    t j ∈ S.Ls i j := by
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨C_lt_ax h.ij h1, hN.mem h ?_ hik h2⟩
  exact S.mono h (C_mem h h1) ((mem_C.1 h1).2.2 i h.2.1) le_rfl le_rfl

theorem xi_Cn (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : S.xi i j (t j) ≤ t i := by
  by_contra hlt
  have h1 : t i < S.xi i j (t j) := by omega
  unfold xi at h1
  rw [S.lt_ln h] at h1
  have h2 := S.mx_succ (mem_C.1 ht).1 k
  rw [upd_pt_k h, (mem_C.1 ht).2.1] at h2
  exact h2 h1

theorem xi_Q (h : D3 i j k) {t : V} (ht : t ∈ S.mi) (hb : pt i j (t i + 1) (t j) 0 ∉ S.T) :
    S.xi i j (t j) = t i + 1 := by
  obtain ⟨h1, h2⟩ := mem_mi.1 ht
  have hT := (S.mem_mx.1 h1).1
  rw [eq_pt h t] at hT
  unfold xi
  apply Nat.le_antisymm
  · by_contra hlt
    have : t i + 1 < S.ln i j (t j) 1 := by omega
    rw [S.lt_ln h] at this
    exact hb (S.mono h this le_rfl le_rfl (Nat.zero_le _))
  · have : t i < S.ln i j (t j) 1 := (S.lt_ln h).2 (S.mono h hT le_rfl le_rfl (h2 k))
    omega

/-- Part (c): the owners of the lines of one family. -/
theorem NoG.family (hN : S.NoG) (h : D3 i j k) (hik : S.W i k 1) (Q : Finset V) (hQ : Q ⊆ S.mi)
    (hb : ∀ t ∈ Q, pt i j (t i + 1) (t j) 0 ∉ S.T) :
    (S.Cn k j).card + Q.card ≤ (S.Ls i j).card ∧
    ∑ t ∈ S.Cn k j, S.xi i j (t j) + ∑ t ∈ Q, (t i + 1) + (S.Ls i j).card
      ≤ (S.in1 k).card + 2 * (S.Cn k j).card + 2 * Q.card := by
  classical
  set X := (S.Cn k j).image fun t => t j with hX
  set Y := Q.image fun t => t j with hY
  have iX : Set.InjOn (fun t : V => t j) (S.Cn k j) := fun t ht s hs he =>
    C_inj h.ij (mem_filter.1 (mem_coe.1 ht)).1 (mem_filter.1 (mem_coe.1 hs)).1 he
  have iY : Set.InjOn (fun t : V => t j) Q := by
    intro t ht s hs he
    have he : t j = s j := he
    have ht' := hQ (mem_coe.1 ht)
    have hs' := hQ (mem_coe.1 hs)
    have e1 := xi_Q h ht' (hb t (mem_coe.1 ht))
    have e2 := xi_Q h hs' (hb s (mem_coe.1 hs))
    have e3 : t i = s i := by rw [he] at e1; omega
    obtain ⟨t1, -⟩ := mem_mi.1 ht'
    obtain ⟨s1, -⟩ := mem_mi.1 hs'
    rcases Nat.le_total (t k) (s k) with hle | hle
    · exact ((S.mem_mx.1 t1).2 s (S.mem_mx.1 s1).1 ((le3 h).2 ⟨e3.le, he.le, hle⟩)).symm
    · exact (S.mem_mx.1 s1).2 t (S.mem_mx.1 t1).1 ((le3 h).2 ⟨e3.ge, he.ge, hle⟩)
  have cX : X.card = (S.Cn k j).card := card_image_of_injOn iX
  have cY : Y.card = Q.card := card_image_of_injOn iY
  have dXY : Disjoint X Y := by
    rw [disjoint_left]
    intro c hc hd
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
    obtain ⟨s, hs, he⟩ := mem_image.1 hd
    have he : s j = t j := he
    have e1 := xi_Cn h (mem_filter.1 ht).1
    have e2 := xi_Q h (hQ hs) (hb s hs)
    rw [he] at e2
    apply hb s hs
    rw [he]
    exact S.mono h (C_mem h (mem_filter.1 ht).1) (by omega) le_rfl le_rfl
  have hsub : X ∪ Y ⊆ S.Ls i j := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
      exact hN.Cn_Ls h hik ht
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
      obtain ⟨s1, s2⟩ := mem_mi.1 (hQ hs)
      have hT := (S.mem_mx.1 s1).1
      refine mem_filter.2 ⟨mem_Ico.2 ⟨s2 j, S.coord_lt_ax hT j⟩, ?_⟩
      rw [eq_pt h s] at hT
      exact S.mono h hT (s2 i) le_rfl (s2 k)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint dXY, cX, cY] at hcard
  refine ⟨hcard, ?_⟩
  have h1 := sum_sdiff (f := fun c => S.xi i j c) hsub
  rw [sum_Ls h, sum_union dXY, hX, hY, sum_image iX, sum_image iY] at h1
  have h2 : ∑ t ∈ Q, S.xi i j (t j) = ∑ t ∈ Q, (t i + 1) :=
    sum_congr rfl fun t ht => xi_Q h (hQ ht) (hb t ht)
  rw [h2] at h1
  have h3 : (S.Ls i j \ (X ∪ Y)).card * 2 ≤ ∑ c ∈ S.Ls i j \ (X ∪ Y), S.xi i j c := by
    have := card_nsmul_le_sum (S.Ls i j \ (X ∪ Y)) (fun c => S.xi i j c) 2
      fun c hc => xi_two h (mem_sdiff.1 hc).1
    simpa using this
  rw [card_sdiff_of_subset hsub, card_union_of_disjoint dXY, cX, cY] at h3
  rw [← hX, ← hY] at h1
  omega

/-- Part (d). -/
theorem NoG.card_Ls (hN : S.NoG) (h : D3 i j k) (hik : S.W i k 1) :
    (S.Ls i j).card = (S.As j).card := by
  congr 1
  unfold Ls As
  refine filter_congr fun c _ => ⟨fun hc l hl => ?_, fun hc => ?_⟩
  · rcases h.all l with rfl | rfl | rfl
    · have : pt l j 1 c 0 ∈ S.T := S.mono h hc le_rfl le_rfl (Nat.zero_le _)
      rw [pt_ij h] at this
      exact this
    · exact absurd rfl hl
    · have : pt i j 0 c 1 ∈ S.T := S.mono h hc (Nat.zero_le _) le_rfl le_rfl
      rw [pt_ij h, pt_jk h.ij] at this
      exact this
  · refine hN.mem h ?_ hik (hc k h.2.2.symm)
    rw [pt_ij h]
    exact hc i h.1

/-- All three planes are non-trivial. -/
def Full (S : Stair) : Prop := ∀ i j : Fin 3, i ≠ j → S.W i j 1

theorem card_Np (k : Fin 3) : (S.Np k).card = (S.in1 k).card := by
  refine card_nbij' (fun u => Function.update u k 1) (fun u => Function.update u k 0) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hu)
    obtain ⟨-, -, h3⟩ := mem_filter.1 h1
    refine mem_coe.2 (mem_filter.2 ⟨h2, Function.update_self _ _ _, fun l hl => ?_⟩)
    show 1 ≤ Function.update u k 1 l
    rw [Function.update_of_ne hl]; exact h3 l hl
  · intro u hu
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hu)
    have hu1 : Function.update u k 1 = u := by rw [← h2]; exact Function.update_eq_self _ _
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨?_, Function.update_self _ _ _, fun l hl => ?_⟩,
      ?_⟩)
    · exact S.down h1 (update_le_iff.2 ⟨Nat.zero_le _, fun q _ => le_rfl⟩)
    · show 1 ≤ Function.update u k 0 l
      rw [Function.update_of_ne hl]; exact h3 l hl
    · simp only [Function.update_idem]
      rw [hu1]; exact h1
  · intro u hu
    obtain ⟨h1, -⟩ := mem_filter.1 (mem_coe.1 hu)
    obtain ⟨-, h2, -⟩ := mem_filter.1 h1
    simp only [Function.update_idem]
    rw [← h2]; exact Function.update_eq_self _ _
  · intro u hu
    obtain ⟨-, h2, -⟩ := mem_filter.1 (mem_coe.1 hu)
    simp only [Function.update_idem]
    rw [← h2]; exact Function.update_eq_self _ _

/-- Part (e): one direction. -/
theorem NoG.direction (hN : S.NoG) (hF : S.Full) (h : D3 i j k) :
    (S.Cn k j).card + (S.Cn j k).card + S.mi.card ≤ (S.As j).card + (S.As k).card ∧
    (S.inn.filter fun u => S.tv i u ∈ S.mx).card
      + ((S.Np i).filter fun u => S.tv i u ∈ S.mx).card
      + ((S.Np j).filter fun u => S.tv i u ∈ S.mx).card
      + ((S.Np k).filter fun u => S.tv i u ∈ S.mx).card + (S.As j).card + (S.As k).card
      ≤ (S.in1 j).card + (S.in1 k).card + (S.Cn k j).card + (S.Cn j k).card + 2 * S.mi.card := by
  classical
  set Q1 := S.mi.filter fun t => pt i j (t i + 1) (t j) 0 ∉ S.T with hQ1
  set Q2 := S.mi.filter fun t => ¬ pt i j (t i + 1) (t j) 0 ∉ S.T with hQ2
  have hQ : Q1.card + Q2.card = S.mi.card := card_filter_add_card_filter_not _
  have hQs : ∑ t ∈ Q1, (t i + 1) + ∑ t ∈ Q2, (t i + 1) = ∑ t ∈ S.mi, (t i + 1) :=
    sum_filter_add_sum_filter_not _ _ _
  have hb2 : ∀ t ∈ Q2, pt i k (t i + 1) (t k) 0 ∉ S.T := by
    intro t ht hc
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    rw [not_not] at h2
    obtain ⟨h3, -⟩ := mem_mi.1 h1
    have h4 := S.mx_succ h3 i
    rw [upd_pt_i h] at h4
    refine h4 (hN.mem h h2 hc ?_)
    have hT := (S.mem_mx.1 h3).1
    rw [eq_pt h t] at hT
    have : pt i j 0 (t j) (t k) ∈ S.T := S.mono h hT (Nat.zero_le _) le_rfl le_rfl
    rw [pt_ij h, pt_jk h.ij] at this
    exact this
  obtain ⟨f1, f2⟩ := hN.family h (hF i k h.2.1) Q1 (filter_subset _ _)
    fun t ht => (mem_filter.1 ht).2
  obtain ⟨g1, g2⟩ := hN.family h.jk (hF i j h.1) Q2 (filter_subset _ _) hb2
  rw [hN.card_Ls h (hF i k h.2.1)] at f1 f2
  rw [hN.card_Ls h.jk (hF i j h.1)] at g1 g2
  have c1 := count_int (S := S) h
  have c2 := count_pl (S := S) h
  have c3 := count_pl (S := S) h.jk
  have e1 : ∑ t ∈ S.Cn k j, (S.xi i j (t j) - 1) + (S.Cn k j).card
      = ∑ t ∈ S.Cn k j, S.xi i j (t j) := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have := xi_two h (hN.Cn_Ls h (hF i k h.2.1) ht)
    omega
  have e2 : ∑ t ∈ S.Cn j k, (S.xi i k (t k) - 1) + (S.Cn j k).card
      = ∑ t ∈ S.Cn j k, S.xi i k (t k) := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have := xi_two h.jk (hN.Cn_Ls h.jk (hF i j h.1) ht)
    omega
  constructor <;> omega

end Wilf.Stair
