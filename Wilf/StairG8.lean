module

public import Wilf.StairG7

/-!
# Theorem G: interior weights, the class (1,b,c), first part
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

/-- The weight of an interior point. -/
def ww (u : V) : ℤ := ∑ l : Fin 3, (-2 * (if u l = 1 then 1 else 0)) + 10

theorem ww_eq (h : D3 i j k) (u : V) : ww u = 10 - 2 * (if u i = 1 then 1 else 0)
    - 2 * (if u j = 1 then 1 else 0) - 2 * (if u k = 1 then 1 else 0) := by
  unfold ww
  rw [sum3z h]
  ring

theorem ww_ge (u : V) : 4 ≤ ww u := by
  rw [ww_eq (d3c 0)]
  split_ifs <;> norm_num

theorem sum_ww (h : D3 i j k) : ∑ u ∈ S.inn, ww u
    = 10 * (S.inn.card : ℤ) - 2 * ((S.in1 i).card + (S.in1 j).card + (S.in1 k).card) := by
  have e : ∀ l, ((S.in1 l).card : ℤ) = ∑ u ∈ S.inn, (if u l = 1 then 1 else 0) := by
    intro l
    rw [in1_sub, card_filter]
    push_cast
    rfl
  rw [e, e, e, sum_congr rfl fun u _ => ww_eq h u, sum_sub_distrib, sum_sub_distrib,
    sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum]
  ring

/-- The columns in direction `i` below the points of `Y`. -/
def cols (i : Fin 3) (d : ℕ) (Y : Finset V) : Finset V :=
  (Y ×ˢ Ico 1 (d + 1)).image fun q => Function.update q.1 i q.2

theorem mem_cols {d : ℕ} {Y : Finset V} {u : V} (hu : u ∈ cols i d Y) :
    ∃ v ∈ Y, (1 ≤ u i ∧ u i ≤ d) ∧ ∀ l, l ≠ i → u l = v l := by
  obtain ⟨⟨v, x⟩, hq, rfl⟩ := mem_image.1 hu
  obtain ⟨h1, h2⟩ := mem_product.1 hq
  obtain ⟨h3, h4⟩ := mem_Ico.1 h2
  refine ⟨v, h1, ?_, fun l hl => Function.update_of_ne hl _ _⟩
  simp only [Function.update_self]
  exact ⟨h3, by omega⟩

theorem sum_cols (h : D3 i j k) (d : ℕ) (hd : 1 ≤ d) (Y : Finset V) (hY : ∀ v ∈ Y, v i = d) :
    ∑ u ∈ cols i d Y, ww u = ∑ v ∈ Y, ((d : ℤ) * (10 - 2 * (if v j = 1 then 1 else 0)
      - 2 * (if v k = 1 then 1 else 0)) - 2) := by
  unfold cols
  rw [sum_image, sum_product]
  · refine sum_congr rfl fun v _ => ?_
    have e : ∀ x ∈ Ico 1 (d + 1), ww (Function.update v i x)
        = (10 - 2 * (if v j = 1 then 1 else 0) - 2 * (if v k = 1 then 1 else 0))
          - 2 * (if x = 1 then 1 else 0) := by
      intro x _
      rw [ww_eq h, Function.update_self, Function.update_of_ne h.1.symm,
        Function.update_of_ne h.2.1.symm]
      ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum,
      sum_ite_eq', ite_eq_left (mem_Ico.2 ⟨le_rfl, by omega⟩)]
    push_cast
    ring
  · rintro ⟨v, x⟩ hv ⟨w, y⟩ hw he
    have hv1 := (mem_product.1 (mem_coe.1 hv)).1
    have hw1 := (mem_product.1 (mem_coe.1 hw)).1
    simp only at he hv1 hw1
    have e1 := congrFun he i
    rw [Function.update_self, Function.update_self] at e1
    have e2 : v = w := by
      apply ext3 h
      · rw [hY v hv1, hY w hw1]
      · have := congrFun he j
        rwa [Function.update_of_ne h.1.symm, Function.update_of_ne h.1.symm] at this
      · have := congrFun he k
        rwa [Function.update_of_ne h.2.1.symm, Function.update_of_ne h.2.1.symm] at this
    rw [e1, e2]

theorem cols_sub {d : ℕ} {Y : Finset V} (hY : ∀ v ∈ Y, v ∈ S.inn ∧ v i = d) :
    cols i d Y ⊆ S.inn := by
  intro u hu
  obtain ⟨v, hv, ⟨h1, h2⟩, h3⟩ := mem_cols hu
  obtain ⟨h4, h5⟩ := hY v hv
  obtain ⟨h6, h7⟩ := mem_filter.1 h4
  refine mem_filter.2 ⟨S.down h6 fun l => ?_, fun l => ?_⟩
  · by_cases hl : l = i
    · subst hl
      show u l ≤ v l
      rw [h5]; exact h2
    · exact (h3 l hl).le
  · by_cases hl : l = i
    · subst hl; exact h1
    · rw [h3 l hl]; exact h7 l

/-- The points `u_i < g_i`, `u_j ≥ g_j` of the interior. -/
def Rg (S : Stair) (i j : Fin 3) : Finset V := S.inn.filter fun u => u i < S.g i ∧ S.g j ≤ u j

/-- Labels in direction `i` with third coordinate 1: at most one. -/
theorem mg_one (h : D3 i j k) : ((S.mg i).filter fun t => t k = 1).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨a1, a2⟩ := mem_filter.1 ha
  obtain ⟨b1, b2⟩ := mem_filter.1 hb
  obtain ⟨a3, a4⟩ := S.mem_mg.1 a1
  obtain ⟨b3, b4⟩ := S.mem_mg.1 b1
  have e1 := (S.lg_spec h.rot a3 a4).1
  have e2 := (S.lg_spec h.rot b3 b4).1
  exact S.mx_eq_of h.jk a3 b3 (by omega) (by omega)

/-- The net weight of the region `Rg`, with additional columns `X`. -/
theorem net_ge (h : D3 i j k) (hi : 2 ≤ S.g i) (hj : 2 ≤ S.g j) (X : Finset V)
    (hX : ∀ v ∈ X, v ∈ S.inn ∧ v i = S.g i - 1 ∧ S.g j ≤ v j ∧ v k = 1) :
    (8 * ((S.g i : ℤ) - 1) - 2) * ((X ∪ (S.mg i).filter fun t => t k = 1).card : ℤ)
      - (6 * (S.g i : ℤ) - 4) * (((S.mg i).filter fun t => t k = 1).card : ℤ)
      ≤ ∑ u ∈ S.Rg i j, ww u - (S.gam i : ℤ) * (6 * S.g i - 4) := by
  classical
  set d := S.g i - 1 with hd
  set M1 := (S.mg i).filter fun t => t k = 1 with hM1
  set M2 := (S.mg i).filter fun t => ¬ t k = 1 with hM2
  set Y := (X ∪ M1) ∪ M2 with hY
  have hmg : ∀ t ∈ S.mg i, t ∈ S.inn ∧ t i = d ∧ S.g j ≤ t j := by
    intro t ht
    obtain ⟨h1, h2⟩ := S.mem_mg.1 ht
    obtain ⟨a, b, c⟩ := S.lg_spec h.rot h1 h2
    have gk := S.gpos k
    refine ⟨mem_filter.2 ⟨S.mx_mem h1, fun l => ?_⟩, by omega, b⟩
    rcases h.all l with rfl | rfl | rfl <;> omega
  have hYp : ∀ v ∈ Y, v ∈ S.inn ∧ v i = d ∧ S.g j ≤ v j := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · rcases mem_union.1 hv with hv | hv
      · obtain ⟨a, b, c, -⟩ := hX v hv; exact ⟨a, b, c⟩
      · exact hmg v (mem_filter.1 hv).1
    · exact hmg v (mem_filter.1 hv).1
  have hsub : cols i d Y ⊆ S.Rg i j := by
    intro u hu
    obtain ⟨v, hv, ⟨h1, h2⟩, h3⟩ := mem_cols hu
    refine mem_filter.2 ⟨cols_sub (fun v hv => ⟨(hYp v hv).1, (hYp v hv).2.1⟩) hu, by omega, ?_⟩
    rw [h3 j h.1.symm]
    exact (hYp v hv).2.2
  have hsum : ∑ u ∈ cols i d Y, ww u ≤ ∑ u ∈ S.Rg i j, ww u :=
    sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by have := ww_ge u; linarith
  rw [sum_cols h d (by omega) Y fun v hv => (hYp v hv).2.1] at hsum
  have hdis : Disjoint (X ∪ M1) M2 := by
    rw [disjoint_left]
    intro v hv hv2
    have h2 := (mem_filter.1 hv2).2
    rcases mem_union.1 hv with hv | hv
    · exact h2 (hX v hv).2.2.2
    · exact h2 (mem_filter.1 hv).2
  rw [hY, sum_union hdis] at hsum
  have e1 : ∑ v ∈ X ∪ M1, ((d : ℤ) * (10 - 2 * (if v j = 1 then 1 else 0)
      - 2 * (if v k = 1 then 1 else 0)) - 2) = ((X ∪ M1).card : ℤ) * (8 * d - 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    have hk1 : v k = 1 := by
      rcases mem_union.1 hv with hv | hv
      · exact (hX v hv).2.2.2
      · exact (mem_filter.1 hv).2
    have hj1 : v j ≠ 1 := by
      have := (hYp v (mem_union_left _ hv)).2.2
      omega
    rw [ite_eq_right hj1, ite_eq_left hk1]
    ring
  have e2 : ∑ v ∈ M2, ((d : ℤ) * (10 - 2 * (if v j = 1 then 1 else 0)
      - 2 * (if v k = 1 then 1 else 0)) - 2) = (M2.card : ℤ) * (10 * d - 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    have hk1 := (mem_filter.1 hv).2
    have hj1 : v j ≠ 1 := by
      have := (hYp v (mem_union_right _ hv)).2.2
      omega
    rw [ite_eq_right hj1, ite_eq_right hk1]
    ring
  rw [e1, e2] at hsum
  have hgam : S.gam i = M1.card + M2.card := by
    rw [← S.card_mg, hM1, hM2]
    exact (card_filter_add_card_filter_not _).symm
  have hdz : (d : ℤ) = (S.g i : ℤ) - 1 := by omega
  have hd1 : (1 : ℤ) ≤ d := by omega
  rw [hgam]
  push_cast
  rw [← hdz]
  have e3 : (6 * (S.g i : ℤ) - 4) = 6 * d + 2 := by rw [hdz]; ring
  rw [e3]
  have hM2n : (0 : ℤ) ≤ M2.card := Int.natCast_nonneg _
  nlinarith

/-- Two simple forms of `net_ge`. -/
theorem net_ge' (h : D3 i j k) (hi : 2 ≤ S.g i) (hj : 2 ≤ S.g j) (X : Finset V)
    (hX : ∀ v ∈ X, v ∈ S.inn ∧ v i = S.g i - 1 ∧ S.g j ≤ v j ∧ v k = 1) :
    (8 * ((S.g i : ℤ) - 1) - 2) * (X.card : ℤ) - (6 * (S.g i : ℤ) - 4)
      ≤ ∑ u ∈ S.Rg i j, ww u - (S.gam i : ℤ) * (6 * S.g i - 4) := by
  classical
  refine le_trans ?_ (net_ge h hi hj X hX)
  have h1 : X.card ≤ (X ∪ (S.mg i).filter fun t => t k = 1).card := card_le_card subset_union_left
  have h2 := mg_one (S := S) h
  have h1' : (X.card : ℤ) ≤ (X ∪ (S.mg i).filter fun t => t k = 1).card := by exact_mod_cast h1
  have h2' : (((S.mg i).filter fun t => t k = 1).card : ℤ) ≤ 1 := by exact_mod_cast h2
  have h3 : (2 : ℤ) ≤ S.g i := by exact_mod_cast hi
  nlinarith

/-- The box below `(g_i, g_j)` in the first layer. -/
def coreB (S : Stair) (i j : Fin 3) : Finset V :=
  (Ico 1 (S.g i) ×ˢ Ico 1 (S.g j)).image fun q => pt i j q.1 q.2 1

theorem sum_coreB (h : D3 i j k) (hi : 2 ≤ S.g i) (hj : 2 ≤ S.g j) :
    ∑ u ∈ S.coreB i j, ww u = 8 * ((S.g i : ℤ) - 1) * ((S.g j : ℤ) - 1) - 2 * ((S.g i : ℤ) - 1)
      - 2 * ((S.g j : ℤ) - 1) := by
  unfold coreB
  rw [sum_image, sum_product]
  · have e : ∀ x ∈ Ico 1 (S.g i), ∑ y ∈ Ico 1 (S.g j), ww (pt i j x y 1)
        = ((S.g j : ℤ) - 1) * (8 - 2 * (if x = 1 then 1 else 0)) - 2 := by
      intro x _
      have e2 : ∀ y ∈ Ico 1 (S.g j), ww (pt i j x y 1)
          = (8 - 2 * (if x = 1 then 1 else 0)) - 2 * (if y = 1 then 1 else 0) := by
        intro y _
        rw [ww_eq h, pt_i h, pt_j h, pt_k h, ite_eq_left rfl]
        ring
      rw [sum_congr rfl e2, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum,
        sum_ite_eq', ite_eq_left (mem_Ico.2 ⟨le_rfl, by omega⟩)]
      have : ((S.g j - 1 : ℕ) : ℤ) = (S.g j : ℤ) - 1 := by omega
      rw [this]
      ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const,
      Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum, sum_ite_eq',
      ite_eq_left (mem_Ico.2 ⟨le_rfl, by omega⟩)]
    have : ((S.g i - 1 : ℕ) : ℤ) = (S.g i : ℤ) - 1 := by omega
    rw [this]
    ring
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ he
    have e1 := congrFun he i
    have e2 := congrFun he j
    simp only [pt_i h, pt_j h] at e1 e2
    rw [e1, e2]

/-- The part below the box, and two regions. -/
theorem region_B (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1) :
    S.coreB i j ∪ S.Rg i j ∪ S.Rg j i ⊆ S.inn ∧ ∑ u ∈ S.coreB i j ∪ S.Rg i j ∪ S.Rg j i, ww u
      = ∑ u ∈ S.coreB i j, ww u + ∑ u ∈ S.Rg i j, ww u + ∑ u ∈ S.Rg j i, ww u := by
  classical
  have d1 : Disjoint (S.coreB i j) (S.Rg i j) := by
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨⟨x, y⟩, hq, rfl⟩ := mem_image.1 hu
    have h1 := (mem_filter.1 hv).2.2
    have h2 := mem_Ico.1 (mem_product.1 hq).2
    rw [pt_j h] at h1
    simp only at h1 h2
    omega
  have d2 : Disjoint (S.coreB i j ∪ S.Rg i j) (S.Rg j i) := by
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hv
    rcases mem_union.1 hu with hu | hu
    · obtain ⟨⟨x, y⟩, hq, rfl⟩ := mem_image.1 hu
      have h2 := mem_Ico.1 (mem_product.1 hq).1
      rw [pt_i h] at h4
      simp only at h2 h4
      omega
    · have := (mem_filter.1 hu).2
      omega
  refine ⟨?_, by rw [sum_union d2, sum_union d1]⟩
  intro u hu
  rcases mem_union.1 hu with hu | hu
  · rcases mem_union.1 hu with hu | hu
    · obtain ⟨⟨x, y⟩, hq, rfl⟩ := mem_image.1 hu
      obtain ⟨a, b⟩ := mem_product.1 hq
      have a' := mem_Ico.1 a
      have b' := mem_Ico.1 b
      simp only at a' b' ⊢
      have : pt j k y 1 x ∈ S.T := hg.pt_mem h.rot (by omega) (by omega) (by omega)
      have e : pt j k y 1 x = pt i j x y 1 := by
        rw [pt_jk h.rot, pt_ij h.ij]
      rw [e] at this
      refine mem_filter.2 ⟨this, fun l => ?_⟩
      rcases h.all l with rfl | rfl | rfl
      · rw [pt_i h]; omega
      · rw [pt_j h]; omega
      · rw [pt_k h]
    · exact (mem_filter.1 hu).1
  · exact (mem_filter.1 hu).1

/-- The interior contains the part below the box, and two regions. -/
theorem inn_ge_B (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1) :
    ∑ u ∈ S.coreB i j, ww u + ∑ u ∈ S.Rg i j, ww u + ∑ u ∈ S.Rg j i, ww u ≤ ∑ u ∈ S.inn, ww u := by
  classical
  obtain ⟨h1, h2⟩ := region_B hg h hk
  rw [← h2]
  exact sum_le_sum_of_subset_of_nonneg h1 fun u _ _ => by have := ww_ge u; linarith

/-- The same with one more point. -/
theorem inn_ge_B' (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1) {v : V} (hv : v ∈ S.inn)
    (hn : v ∉ S.coreB i j ∪ S.Rg i j ∪ S.Rg j i) :
    ∑ u ∈ S.coreB i j, ww u + ∑ u ∈ S.Rg i j, ww u + ∑ u ∈ S.Rg j i, ww u + ww v
      ≤ ∑ u ∈ S.inn, ww u := by
  classical
  obtain ⟨h1, h2⟩ := region_B hg h hk
  rw [← h2, add_comm, ← sum_insert hn]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => by have := ww_ge u; linarith
  intro u hu
  rcases mem_insert.1 hu with rfl | hu
  · exact hv
  · exact h1 hu

/-- Corners of type `g` lie above `(g_i, g_j)`. -/
theorem G_ge (h : D3 i j k) {t : V} (ht : t ∈ (S.C k).filter
    (fun t => S.W i k (t i) ∧ S.W j k (t j))) : S.g k = 1 ∧ S.g i ≤ t i ∧ S.g j ≤ t j := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
  obtain ⟨c1, c2, c3⟩ := mem_C.1 h1
  have h4 := S.mx_succ c1 k
  rw [upd_pt_k h, c2] at h4
  have hg : S.g i ≤ t i ∧ S.g j ≤ t j ∧ S.g k ≤ 0 + 1 := by
    by_contra hc
    refine h4 ((S.mem_iff h _ _ _).2 ⟨C_mem h h1, ?_, ?_, hc⟩)
    · rw [pt_jk h]; exact h2
    · rw [pt_ij h, pt_jk h.ij]; exact h3
  have := S.gpos k
  exact ⟨by omega, hg.1, hg.2.1⟩

/-- The (A) line of a corner of type `g`. -/
theorem G_line (h : D3 i j k) {t : V} (ht : t ∈ (S.C k).filter
    (fun t => S.W i k (t i) ∧ S.W j k (t j))) :
    psi3 (t i + 1 - S.g i) ≤ S.wl i j k (t j) := by
  obtain ⟨g1, g2, g3⟩ := G_ge h ht
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
  have hl := (C_line h h1).1
  have hx := mem_Ico.1 (C_lt_ax h.ij h1)
  have hn' : 2 ≤ S.n k j (t j) := (two_le_n h.rot.ij).2 h3
  have hlt := S.xi_lt_of_Tp h (by omega) (C_Tp h h1)
  have hc := S.xi_class h hn' hlt
  rw [ite_eq_left ⟨g1, g3⟩] at hc
  have hln : t i < S.ln i j 0 1 := by
    rw [S.lt_ln h, pt_jk h]; exact h2
  have hmin : min (S.ln i j 0 1) (S.g i) = S.g i := min_eq_right (by omega)
  rw [hmin] at hc
  have gi := S.gpos i
  have hfr : S.fr i j (t j) = t i + 1 - S.g i := by
    unfold fr
    rw [hl, hc]
    omega
  rw [← hfr]
  exact line_corner h (mem_filter.2 ⟨h1, h3⟩)

theorem psi3_pair {a b : ℕ} (h : a ≠ b) : -3 ≤ psi3 a + psi3 b := by
  by_cases ha : a = 2
  · have h1 := psi3_ge' (f := b) (by omega)
    have h2 := psi3_ge a
    linarith
  · have h1 := psi3_ge' ha
    have h2 := psi3_ge b
    linarith

/-- One line at an (A) point that is not realized. -/
theorem NR_seven (h : D3 i j k) {c : ℕ} (hc : c ∈ S.As j) (ht : ¬ S.Tp i j c)
    (hR : ¬ S.Real i j c) : 7 ≤ S.NR i j k := by
  classical
  have h1 := (mem_As_iff h).1 hc
  have h2 := wl_N h h1.1.2 hR
  have h3 : 2 ≤ S.n i j c := (two_le_n h).2 h1.2.1
  have h4 : S.wl i j k c ≤ S.NR i j k := by
    unfold NR
    refine single_le_sum (f := fun c => S.wl i j k c) (fun x hx => ?_) (mem_filter.2 ⟨hc, ht⟩)
    obtain ⟨a, b⟩ := mem_filter.1 hx
    exact wline_A h ((mem_As_iff h).1 a).1.2 b
  omega

end Wilf.Stair
