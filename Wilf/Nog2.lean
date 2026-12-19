module

public import Wilf.Nog1

/-!
# Staircases without a full-support minimal non-member: axes and counting
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable {S : Stair} {i j k : Fin 3}

/-- Statement (2): many free points. -/
theorem card_Rp (h : D3 i j k) : (S.C k).card * (S.C k).card + (S.C k).card
    ≤ 2 * (S.Rp k).card + 2 * ((S.Cn k j).card * (S.Cn k i).card) := by
  classical
  set c := S.C k with hc
  set P := (c ×ˢ c).filter fun p => p.2 i ≤ p.1 i with hP
  set P' := (c ×ˢ c).filter fun p => ¬ p.2 i ≤ p.1 i with hP'
  set D := (c ×ˢ c).filter fun p => p.1 = p.2 with hD
  have h1 : P.card + P'.card = c.card * c.card := by
    rw [hP, hP', card_filter_add_card_filter_not, card_product]
  have hDc : D.card = c.card := by
    refine card_nbij' (fun p => p.1) (fun t => (t, t)) ?_ ?_ ?_ ?_
    · intro p hp
      exact mem_coe.2 (mem_product.1 (mem_filter.1 (mem_coe.1 hp)).1).1
    · intro t ht
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨ht, ht⟩, rfl⟩)
    · rintro ⟨a, b⟩ hp
      have : a = b := (mem_filter.1 (mem_coe.1 hp)).2
      subst this; rfl
    · intro t _; rfl
  have h2 : P'.card + D.card ≤ P.card := by
    have hsw : P'.card = (P'.image Prod.swap).card :=
      (card_image_of_injective _ Prod.swap_injective).symm
    have hdis : Disjoint (P'.image Prod.swap) D := by
      rw [disjoint_left]
      intro p hp hd
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      have e1 := (mem_filter.1 hq).2
      have e2 : q.2 = q.1 := (mem_filter.1 hd).2
      rw [e2] at e1
      exact e1 le_rfl
    rw [hsw, ← card_union_of_disjoint hdis]
    refine card_le_card fun p hp => ?_
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨e1, e2⟩ := mem_filter.1 hq
      obtain ⟨e3, e4⟩ := mem_product.1 e1
      refine mem_filter.2 ⟨mem_product.2 ⟨e4, e3⟩, ?_⟩
      show q.1 i ≤ q.2 i
      omega
    · obtain ⟨e1, e2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨e1, by rw [e2]⟩
  have h3 : P.card ≤ (S.Rp k).card + (S.Cn k j).card * (S.Cn k i).card := by
    set f : V × V → V := fun p => pt i j (p.2 i) (p.1 j) 0 with hf
    have hspl := card_filter_add_card_filter_not (s := P) (fun p => Function.update (f p) k 1 ∉ S.T)
    have hT : ∀ p ∈ P, f p ∈ S.pl k := by
      intro p hp
      obtain ⟨e1, e2⟩ := mem_filter.1 hp
      obtain ⟨e3, e4⟩ := mem_product.1 e1
      refine mem_filter.2 ⟨S.mono h (C_mem h e3) e2 le_rfl le_rfl, pt_k h _ _ _, fun l hl => ?_⟩
      rcases h.all l with rfl | rfl | rfl
      · rw [hf]; simp only [pt_i h]; exact (mem_C.1 e4).2.2 _ hl
      · rw [hf]; simp only [pt_j h]; exact (mem_C.1 e3).2.2 _ hl
      · exact absurd rfl hl
    have ha : (P.filter fun p => Function.update (f p) k 1 ∉ S.T).card ≤ (S.Rp k).card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro p hp
        obtain ⟨e1, e2⟩ := mem_filter.1 (mem_coe.1 hp)
        exact mem_coe.2 (mem_filter.2 ⟨hT p e1, e2⟩)
      · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq he
        obtain ⟨e3, e4⟩ := mem_product.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 hp)).1).1
        obtain ⟨e5, e6⟩ := mem_product.1 (mem_filter.1 (mem_filter.1 (mem_coe.1 hq)).1).1
        have hi := congrFun he i
        have hj := congrFun he j
        rw [hf] at hi hj
        simp only [pt_i h, pt_j h] at hi hj
        have x1 : b = b' := C_inj h e4 e6 hi
        have x2 : a = a' := C_inj h.ij e3 e5 hj
        rw [x1, x2]
    have hb : (P.filter fun p => ¬ Function.update (f p) k 1 ∉ S.T).card
        ≤ (S.Cn k j).card * (S.Cn k i).card := by
      rw [← card_product]
      refine card_le_card fun p hp => ?_
      obtain ⟨e1, e2⟩ := mem_filter.1 hp
      obtain ⟨e3, e4⟩ := mem_product.1 (mem_filter.1 e1).1
      rw [not_not, hf, update_k h] at e2
      refine mem_product.2 ⟨mem_filter.2 ⟨e3, ?_⟩, mem_filter.2 ⟨e4, ?_⟩⟩
      · have : pt i j 0 (p.1 j) 1 ∈ S.T := S.mono h e2 (Nat.zero_le _) le_rfl le_rfl
        rw [pt_ij h, pt_jk h.ij] at this
        exact this
      · have : pt i j (p.2 i) 0 1 ∈ S.T := S.mono h e2 le_rfl (Nat.zero_le _) le_rfl
        rw [pt_jk h] at this
        exact this
    omega
  rw [hDc] at h2
  omega

/-- The axis point `x e_i`. -/
def av (i : Fin 3) (x : ℕ) : V := pt i (i + 1) x 0 0

theorem av_eq (_h : D3 i j k) (x : ℕ) : av i x = pt i j x 0 0 := by
  unfold av pt
  funext l
  by_cases h1 : l = i <;> simp [h1]

theorem av_mem {x : ℕ} : av i x ∈ S.T ↔ x < S.ax i := by
  have h := d3c i
  rw [S.lt_ax h.ij, av_eq h, pt_ij h]

theorem sum_axp (i : Fin 3) (G : V → ℕ) :
    ∑ u ∈ S.axp i, G u = ∑ x ∈ Ico 1 (S.ax i), G (av i x) := by
  have h := d3c i
  refine sum_nbij' (fun u => u i) (fun x => av i x) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨huT, h1, -⟩ := mem_filter.1 hu
    exact mem_Ico.2 ⟨h1, S.coord_lt_ax huT i⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_Ico.1 hx
    refine mem_filter.2 ⟨av_mem.2 h2, ?_, fun l hl => ?_⟩
    · rw [av_eq h, pt_i h]; exact h1
    · rw [av_eq h]
      rcases h.all l with rfl | rfl | rfl
      · exact absurd rfl hl
      · exact pt_j h _ _ _
      · exact pt_k h _ _ _
  · intro u hu
    obtain ⟨-, -, h0⟩ := mem_filter.1 hu
    rw [av_eq h]
    apply ext3 h
    · rw [pt_i h]
    · rw [pt_j h, h0 _ h.1.symm]
    · rw [pt_k h, h0 _ h.2.1.symm]
  · intro x _
    rw [av_eq h, pt_i h]
  · intro u hu
    obtain ⟨-, -, h0⟩ := mem_filter.1 hu
    congr 1
    rw [av_eq h]
    apply ext3 h
    · rw [pt_i h]
    · rw [pt_j h, h0 _ h.1.symm]
    · rw [pt_k h, h0 _ h.2.1.symm]

variable (S)

/-- 1 if the last point of the axis is maximal. -/
def tau (i : Fin 3) : ℕ := if av i (S.ax i - 1) ∈ S.mx then 1 else 0

/-- Axis positions with both plane neighbours in `T`. -/
def As (i : Fin 3) : Finset ℕ := (Ico 1 (S.ax i)).filter fun x => ∀ l, l ≠ i → S.W i l x

/-- The other axis positions. -/
def Ns (i : Fin 3) : Finset ℕ := (Ico 1 (S.ax i)).filter fun x => ¬ ∀ l, l ≠ i → S.W i l x

theorem card_As_add (i : Fin 3) : (S.As i).card + (S.Ns i).card = S.ax i - 1 := by
  unfold As Ns
  rw [card_filter_add_card_filter_not, Nat.card_Ico]

variable {S}

theorem W_of_C (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : S.W i j (t i) :=
  S.mono h (C_mem h ht) le_rfl ((mem_C.1 ht).2.2 j h.2.2) le_rfl

theorem C_lt_ax (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : t i ∈ Ico 1 (S.ax i) :=
  mem_Ico.2 ⟨(mem_C.1 ht).2.2 i h.2.1, S.coord_lt_ax (S.mem_mx.1 (mem_C.1 ht).1).1 i⟩

theorem not_W_tip (h : D3 i j k) (ht : av i (S.ax i - 1) ∈ S.mx) : ¬ S.W i j (S.ax i - 1) := by
  have := S.mx_succ ht j
  rw [av_eq h, update_j h, pt_j h] at this
  exact this

/-- Statement (1): the positions of the corners and of the tip. -/
theorem card_Ns (h : D3 i j k) (h2 : 2 ≤ S.ax i) :
    (S.Cc k i).card + (S.Cc j i).card + S.tau i ≤ (S.Ns i).card := by
  classical
  set X := (S.Cc k i).image fun t => t i with hX
  set Y := (S.Cc j i).image fun t => t i with hY
  have cX : X.card = (S.Cc k i).card := card_image_of_injOn fun t ht s hs he =>
    C_inj h (mem_filter.1 (mem_coe.1 ht)).1 (mem_filter.1 (mem_coe.1 hs)).1 he
  have cY : Y.card = (S.Cc j i).card := card_image_of_injOn fun t ht s hs he =>
    C_inj h.jk (mem_filter.1 (mem_coe.1 ht)).1 (mem_filter.1 (mem_coe.1 hs)).1 he
  have pX : ∀ x ∈ X, x ∈ Ico 1 (S.ax i) ∧ S.W i j x ∧ ¬ S.W i k x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact ⟨C_lt_ax h h1, W_of_C h h1, h2⟩
  have pY : ∀ x ∈ Y, x ∈ Ico 1 (S.ax i) ∧ S.W i k x ∧ ¬ S.W i j x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact ⟨C_lt_ax h.jk h1, W_of_C h.jk h1, h2⟩
  have dXY : Disjoint X Y := disjoint_left.2 fun x hx hy => (pY x hy).2.2 (pX x hx).2.1
  have hsub : X ∪ Y ⊆ S.Ns i := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨h1, -, h3⟩ := pX x hx
      exact mem_filter.2 ⟨h1, fun hc => h3 (hc k h.2.1.symm)⟩
    · obtain ⟨h1, -, h3⟩ := pY x hx
      exact mem_filter.2 ⟨h1, fun hc => h3 (hc j h.1.symm)⟩
  unfold tau
  by_cases ht : av i (S.ax i - 1) ∈ S.mx
  · rw [ite_eq_left ht]
    have hn1 := not_W_tip h ht
    have hn2 := not_W_tip h.jk ht
    have hnot : S.ax i - 1 ∉ X ∪ Y := by
      intro hx
      rcases mem_union.1 hx with hx | hx
      · exact hn1 (pX _ hx).2.1
      · exact hn2 (pY _ hx).2.1
    have hins : insert (S.ax i - 1) (X ∪ Y) ⊆ S.Ns i := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, fun hc => hn1 (hc j h.1.symm)⟩
      · exact hsub hx
    have := card_le_card hins
    rw [card_insert_of_notMem hnot, card_union_of_disjoint dXY, cX, cY] at this
    exact this
  · rw [ite_eq_right ht]
    have := card_le_card hsub
    rw [card_union_of_disjoint dXY, cX, cY] at this
    omega

/-- Corners of type `i` lie in one plane only. -/
theorem one_of_two (h : D3 i j k) : (S.Cc k i).card = 0 ∨ (S.Cc j i).card = 0 := by
  rw [card_eq_zero, card_eq_zero]
  by_contra hc
  push Not at hc
  obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := hc
  obtain ⟨t1, t2⟩ := mem_filter.1 ht
  obtain ⟨s1, s2⟩ := mem_filter.1 hs
  have wt := W_of_C h t1
  have ws := W_of_C h.jk s1
  rcases Nat.le_total (t i) (s i) with hle | hle
  · exact t2 (S.W_mono h hle ws)
  · exact s2 (S.W_mono h.jk hle wt)

/-- The end of a line from an axis point into a plane is a corner, if it is maximal. -/
theorem tv_av_C (h : D3 i j k) {x : ℕ} (hx1 : 1 ≤ x) (hx : x < S.ax i)
    (hm : S.tv j (av i x) ∈ S.mx) (hW : S.W i j x) :
    S.tv j (av i x) ∈ S.C k ∧ S.tv j (av i x) i = x := by
  have huT : av i x ∈ S.T := av_mem.2 hx
  have ei : S.tv j (av i x) i = x := by rw [S.tv_ne h.1, av_eq h, pt_i h]
  have ek : S.tv j (av i x) k = 0 := by rw [S.tv_ne h.2.2.symm, av_eq h, pt_k h]
  refine ⟨mem_C.2 ⟨hm, ek, fun l hl => ?_⟩, ei⟩
  rcases h.all l with rfl | rfl | rfl
  · rw [ei]; exact hx1
  · by_contra h0
    have hz : S.tv l (av i x) l = 0 := by omega
    have := S.tv_end (av i x) l
    rw [upd_pt_j h, hz, ei, ek] at this
    exact this hW
  · exact absurd rfl hl

/-- Pointwise bound on an axis, the part where one plane is left. -/
theorem axis_point_N (h : D3 i j k) {x : ℕ} (hx1 : 1 ≤ x) (hx : x < S.ax i) (hk : ¬ S.W i k x) :
    2 ≤ S.F (av i x) + 2 * (if x = S.ax i - 1 then S.tau i else 0)
      + (if x + 2 = S.ax i then (if 1 ≤ S.tau i ∧ 1 ≤ (S.Cc k i).card + (S.Cc j i).card
          then 1 else 0) else 0) := by
  have huT : av i x ∈ S.T := av_mem.2 hx
  have hself : S.tv k (av i x) = av i x := by
    refine S.tv_self huT ?_
    rw [upd_pt_k h, av_eq h, pt_i h, pt_j h, pt_k h, pt_jk h]
    exact hk
  have htip : S.tv i (av i x) = av i (S.ax i - 1) := by
    rw [av_eq h, av_eq h, S.tv_pt h, ← S.ax_eq h.ij]
  have hF := S.F_eq h (av i x)
  rw [hself, htip] at hF
  have hle : S.ax i - 1 - x ≤ S.ht (av i x) := by
    have h1 := S.le_ht (av_mem.2 (show S.ax i - 1 < S.ax i by omega))
      (show av i x ≤ av i (S.ax i - 1) by
        rw [av_eq h, av_eq h]; exact pt_le h _ _ _ (by omega) le_rfl le_rfl)
    have h2 : (av i (S.ax i - 1) i - av i x i) ≤ ∑ l, (av i (S.ax i - 1) l - av i x l) :=
      single_le_sum (f := fun l => av i (S.ax i - 1) l - av i x l) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
    rw [av_eq h, av_eq h, pt_i h, pt_i h] at h2
    rw [av_eq h, av_eq h] at h1
    rw [av_eq h]
    omega
  by_cases hm : av i (S.ax i - 1) ∈ S.mx
  · have ht : S.tau i = 1 := ite_eq_left hm
    by_cases hx2 : x = S.ax i - 1
    · rw [ite_eq_left hx2, ht]; omega
    · by_cases hx3 : x + 2 = S.ax i
      · rw [ite_eq_left hx3]
        by_cases hj : S.tv j (av i x) ∈ S.mx
        · have hWj : S.W i j x := by
            by_contra hn
            have hsj : S.tv j (av i x) = av i x := by
              refine S.tv_self huT ?_
              rw [upd_pt_j h, av_eq h, pt_i h, pt_j h, pt_k h]
              exact hn
            rw [hsj] at hj
            have := S.ht_eq_zero_of_mx hj
            omega
          obtain ⟨c1, c2⟩ := tv_av_C h hx1 hx hj hWj
          have : 1 ≤ (S.Cc k i).card :=
            card_pos.2 ⟨_, mem_filter.2 ⟨c1, by rw [c2]; exact hk⟩⟩
          rw [ite_eq_left (c := 1 ≤ S.tau i ∧ _) ⟨ht.ge, by omega⟩]
          omega
        · have := S.ht_tv huT j hj
          omega
      · omega
  · have h1 := S.ht_pos_of_not_mx (av_mem.2 (show S.ax i - 1 < S.ax i by omega)) hm
    by_cases hx2 : x = S.ax i - 1
    · rw [← hx2] at h1 hF; omega
    · omega

/-- Pointwise bound on an axis. -/
theorem axis_point (h : D3 i j k) {x : ℕ} (hx1 : 1 ≤ x) (hx : x < S.ax i) :
    2 ≤ S.F (av i x) + 2 * (if x = S.ax i - 1 then S.tau i else 0)
      + (if x + 2 = S.ax i then (if 1 ≤ S.tau i ∧ 1 ≤ (S.Cc k i).card + (S.Cc j i).card
          then 1 else 0) else 0)
      + (if S.tv j (av i x) ∈ S.Cn k i then 1 else 0)
      + (if S.tv k (av i x) ∈ S.Cn j i then 1 else 0) := by
  by_cases hk : S.W i k x
  · by_cases hj : S.W i j x
    · have h3 := S.three_le (av_mem.2 hx)
      rw [S.gd_eq h] at h3
      have a : (if S.tv j (av i x) ∈ S.mx then 1 else 0)
          ≤ (if S.tv j (av i x) ∈ S.Cn k i then 1 else 0) := by
        by_cases hm : S.tv j (av i x) ∈ S.mx
        · obtain ⟨c1, c2⟩ := tv_av_C h hx1 hx hm hj
          have hn : S.tv j (av i x) ∈ S.Cn k i := mem_filter.2 ⟨c1, by rw [c2]; exact hk⟩
          rw [ite_eq_left hn]
          split <;> omega
        · rw [ite_eq_right hm]; exact Nat.zero_le _
      have b : (if S.tv k (av i x) ∈ S.mx then 1 else 0)
          ≤ (if S.tv k (av i x) ∈ S.Cn j i then 1 else 0) := by
        by_cases hm : S.tv k (av i x) ∈ S.mx
        · obtain ⟨c1, c2⟩ := tv_av_C h.jk hx1 hx hm hk
          have hn : S.tv k (av i x) ∈ S.Cn j i := mem_filter.2 ⟨c1, by rw [c2]; exact hj⟩
          rw [ite_eq_left hn]
          split <;> omega
        · rw [ite_eq_right hm]; exact Nat.zero_le _
      have c : (if S.tv i (av i x) ∈ S.mx then 1 else 0) ≤ 1 := by split <;> omega
      omega
    · have := axis_point_N h.jk hx1 hx hj
      rw [add_comm (S.Cc j i).card] at this
      omega
  · have := axis_point_N h hx1 hx hk
    omega

/-- Statement (4). -/
theorem sum_axis (h : D3 i j k) : 2 * (S.ax i - 1) ≤ ∑ u ∈ S.axp i, S.F u + 2 * S.tau i
    + (if 1 ≤ S.tau i ∧ 1 ≤ (S.Cc k i).card + (S.Cc j i).card then 1 else 0)
    + (S.Cn k i).card + (S.Cn j i).card := by
  classical
  rw [sum_axp]
  have hs := sum_le_sum fun x (hx : x ∈ Ico 1 (S.ax i)) =>
    axis_point h (mem_Ico.1 hx).1 (mem_Ico.1 hx).2
  rw [sum_const, Nat.card_Ico, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum] at hs
  have e1 : ∑ x ∈ Ico 1 (S.ax i), (if x = S.ax i - 1 then S.tau i else 0) ≤ S.tau i := by
    rw [sum_ite_eq']
    split <;> omega
  have e2 : ∀ q : ℕ, ∑ x ∈ Ico 1 (S.ax i), (if x + 2 = S.ax i then q else 0) ≤ q := by
    intro q
    have : ∀ x ∈ Ico 1 (S.ax i), (if x + 2 = S.ax i then q else 0)
        ≤ (if x = S.ax i - 2 then q else 0) := by
      intro x hx
      by_cases hx2 : x + 2 = S.ax i
      · rw [ite_eq_left hx2, ite_eq_left (by omega)]
      · rw [ite_eq_right hx2]; exact Nat.zero_le _
    refine (sum_le_sum this).trans ?_
    rw [sum_ite_eq']
    split <;> omega
  have e3 : ∀ {a b : Fin 3}, D3 i a b → ∑ x ∈ Ico 1 (S.ax i),
      (if S.tv a (av i x) ∈ S.Cn b i then 1 else 0) ≤ (S.Cn b i).card := by
    intro a b hab
    rw [← card_filter]
    refine card_le_card_of_injOn (fun x => S.tv a (av i x)) ?_ ?_
    · intro x hx
      exact mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2
    · intro x _ y _ he
      have := congrFun he i
      simp only at this
      rw [S.tv_ne hab.1, S.tv_ne hab.1, av_eq hab, av_eq hab, pt_i hab, pt_i hab] at this
      exact this
  have a1 := e2 (if 1 ≤ S.tau i ∧ 1 ≤ (S.Cc k i).card + (S.Cc j i).card then 1 else 0)
  have a2 := e3 h
  have a3 := e3 h.jk
  omega

end Wilf.Stair
