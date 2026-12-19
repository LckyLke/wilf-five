module

public import Wilf.StairG9

/-!
# Theorem G: the class (1,b,c), conclusion
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

theorem mem_inn3 (h : D3 i j k) {x y z : ℕ} : pt i j x y z ∈ S.inn ↔
    pt i j x y z ∈ S.T ∧ 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z := by
  unfold inn
  rw [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · have := h2 i; rwa [pt_i h] at this
    · have := h2 j; rwa [pt_j h] at this
    · have := h2 k; rwa [pt_k h] at this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun l => ?_⟩
    rcases h.all l with rfl | rfl | rfl
    · rw [pt_i h]; exact h2
    · rw [pt_j h]; exact h3
    · rw [pt_k h]; exact h4

/-- The point `(g_i - 1, g_j, 1)`. -/
theorem base_mem (hg : S.Pg) (h : D3 i j k) (hi : 2 ≤ S.g i) :
    pt i j (S.g i - 1) (S.g j) 1 ∈ S.inn := by
  have gj := S.gpos j
  have gk := S.gpos k
  refine (mem_inn3 h).2 ⟨?_, by omega, by omega, le_rfl⟩
  have : pt j k (S.g j) 1 (S.g i - 1) ∈ S.T := hg.pt_mem h.rot le_rfl (by omega) (by omega)
  have e : pt j k (S.g j) 1 (S.g i - 1) = pt i j (S.g i - 1) (S.g j) 1 := by
    rw [pt_jk h.rot, pt_ij h.ij]
  rwa [e] at this

theorem grown_mem (h : D3 i j k) {t : V} (ht : t ∈ (S.C k).filter
    (fun t => S.W i k (t i) ∧ S.W j k (t j))) (hi : 2 ≤ S.g i) (hj : S.g j + 1 ≤ t j) :
    pt i j (S.g i - 1) (S.g j + 1) 1 ∈ S.inn := by
  obtain ⟨g1, g2, g3⟩ := G_ge h ht
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
  refine (mem_inn3 h).2 ⟨(S.mem_iff h _ _ _).2 ⟨?_, ?_, ?_, ?_⟩, by omega, by omega, le_rfl⟩
  · exact S.mono h (C_mem h h1) (by omega) hj le_rfl
  · rw [pt_jk h]; exact S.W_mono h (by omega) h2
  · rw [pt_ij h, pt_jk h.ij]; exact S.W_mono h.ij hj h3
  · omega

/-- The net weight of a region. -/
noncomputable def Net (S : Stair) (i j : Fin 3) : ℤ :=
  ∑ u ∈ S.Rg i j, ww u - (S.gam i : ℤ) * (6 * S.g i - 4)

theorem Net_base (hg : S.Pg) (h : D3 i j k) (hi : 2 ≤ S.g i) (hj : 2 ≤ S.g j) :
    2 * ((S.g i : ℤ) - 1) - 4 ≤ S.Net i j := by
  have := net_ge' (S := S) h hi hj {pt i j (S.g i - 1) (S.g j) 1} (fun v hv => by
    rw [mem_singleton] at hv
    subst hv
    exact ⟨base_mem hg h hi, pt_i h _ _ _, (pt_j h _ _ _).ge, pt_k h _ _ _⟩)
  rw [card_singleton] at this
  unfold Net
  push_cast at this
  linarith

theorem Net_grown (hg : S.Pg) (h : D3 i j k) (hi : 2 ≤ S.g i) (hj : 2 ≤ S.g j) {t : V}
    (ht : t ∈ (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j))) (hgr : S.g j + 1 ≤ t j) :
    10 * ((S.g i : ℤ) - 1) - 6 ≤ S.Net i j := by
  have hne : pt i j (S.g i - 1) (S.g j) 1 ∉ ({pt i j (S.g i - 1) (S.g j + 1) 1} : Finset V) := by
    rw [mem_singleton]
    intro he
    have := congrFun he j
    rw [pt_j h, pt_j h] at this
    omega
  have := net_ge' (S := S) h hi hj
    {pt i j (S.g i - 1) (S.g j) 1, pt i j (S.g i - 1) (S.g j + 1) 1} (fun v hv => by
    rw [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨base_mem hg h hi, pt_i h _ _ _, (pt_j h _ _ _).ge, pt_k h _ _ _⟩
    · exact ⟨grown_mem h ht hi hgr, pt_i h _ _ _, by rw [pt_j h]; omega, pt_k h _ _ _⟩)
  rw [card_insert_of_notMem hne, card_singleton] at this
  unfold Net
  push_cast at this
  linarith

/-- For `g_i = 2`: the region is a single point, or its net weight is at least 4. -/
theorem Net_two (hg : S.Pg) (h : D3 i j k) (hi : S.g i = 2) (hj : 2 ≤ S.g j)
    {u : V} (hu : u ∈ S.Rg i j) (hne : u ≠ pt i j 1 (S.g j) 1) : 4 ≤ S.Net i j := by
  classical
  obtain ⟨u1, u2, u3⟩ := mem_filter.1 hu
  obtain ⟨u4, u5⟩ := mem_filter.1 u1
  have hb : pt i j 1 (S.g j) 1 ∈ S.inn := by
    have := base_mem hg h (by omega : 2 ≤ S.g i)
    rwa [hi] at this
  have hn := net_ge (S := S) h (by omega) hj {pt i j 1 (S.g j) 1} (fun v hv => by
    rw [mem_singleton] at hv
    subst hv
    exact ⟨hb, by rw [pt_i h, hi], (pt_j h _ _ _).ge, pt_k h _ _ _⟩)
  have h1 := mg_one (S := S) h
  rw [hi] at hn
  rw [Net, hi]
  rcases ((S.mg i).filter fun t => t k = 1).eq_empty_or_nonempty with he | ⟨t, ht⟩
  · rw [he] at hn
    simp only [union_empty, card_singleton, card_empty] at hn
    push_cast at hn ⊢
    linarith
  · obtain ⟨t1, t2⟩ := mem_filter.1 ht
    obtain ⟨t3, t4⟩ := S.mem_mg.1 t1
    obtain ⟨a, b, c⟩ := S.lg_spec h.rot t3 t4
    have hsing : (S.mg i).filter (fun t => t k = 1) = {t} := by
      obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 ⟨t, ht⟩))
      rw [hx] at ht ⊢
      rw [mem_singleton.1 ht]
    have htne : pt i j 1 (S.g j) 1 ∉ ({t} : Finset V) := by
      rw [mem_singleton]
      intro he
      have hle : t ≤ u := by
        rw [← he, le3 h, pt_i h, pt_j h, pt_k h]
        exact ⟨u5 i, u3, u5 k⟩
      have := (S.mem_mx.1 t3).2 u u4 hle
      exact hne (this.trans he.symm)
    rw [hsing] at hn
    have hun : ({pt i j 1 (S.g j) 1} ∪ {t} : Finset V) = insert (pt i j 1 (S.g j) 1) {t} := rfl
    rw [hun, card_insert_of_notMem htne, card_singleton] at hn
    push_cast at hn ⊢
    linarith

theorem int_B (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1) (hi : 2 ≤ S.g i) (hj : 2 ≤ S.g j) :
    8 * ((S.g i : ℤ) - 1) * ((S.g j : ℤ) - 1) - 2 * ((S.g i : ℤ) - 1) - 2 * ((S.g j : ℤ) - 1)
      + S.Net i j + S.Net j i
      ≤ ∑ u ∈ S.inn, ww u - (S.gam i : ℤ) * (6 * S.g i - 4) - (S.gam j : ℤ) * (6 * S.g j - 4) := by
  have h1 := inn_ge_B hg h hk
  rw [sum_coreB h hi hj] at h1
  unfold Net
  linarith

/-- The part of the plane `k` and of the interior. -/
noncomputable def PB (S : Stair) (i j k : Fin 3) : ℤ :=
  ∑ u ∈ S.inn, ww u - (S.gam i : ℤ) * (6 * S.g i - 4) - (S.gam j : ℤ) * (6 * S.g j - 4)
    + S.Gk i j k + S.NRs i j k

theorem three_points (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1) (hgi : S.g i = 2)
    (hgj : S.g j = 2) (hint : ¬ 4 ≤ ∑ u ∈ S.inn, ww u - (S.gam i : ℤ) * (6 * S.g i - 4)
      - (S.gam j : ℤ) * (6 * S.g j - 4)) :
    ∀ u ∈ S.inn, u = pt i j 1 1 1 ∨ u = pt i j 1 2 1 ∨ u = pt i j 2 1 1 := by
  classical
  have hi : 2 ≤ S.g i := by omega
  have hj : 2 ≤ S.g j := by omega
  have bi : -2 ≤ S.Net i j := by
    have := Net_base hg h hi hj
    rw [hgi] at this; push_cast at this; linarith
  have bj : -2 ≤ S.Net j i := by
    have := Net_base hg h.ij hj hi
    rw [hgj] at this; push_cast at this; linarith
  have hI := int_B hg h hk hi hj
  have hc4 : 8 * ((S.g i : ℤ) - 1) * ((S.g j : ℤ) - 1) - 2 * ((S.g i : ℤ) - 1)
      - 2 * ((S.g j : ℤ) - 1) = 4 := by rw [hgi, hgj]; norm_num
  rw [hc4] at hI
  intro u hu
  obtain ⟨uT, up⟩ := mem_filter.1 hu
  by_contra hc
  push Not at hc
  by_cases ui : u i < 2
  · by_cases uj : u j < 2
    · have hsub : u ∉ S.coreB i j ∪ S.Rg i j ∪ S.Rg j i := by
        intro hm
        rcases mem_union.1 hm with hm | hm
        · rcases mem_union.1 hm with hm | hm
          · obtain ⟨⟨x, y⟩, hq, he⟩ := mem_image.1 hm
            obtain ⟨a, b⟩ := mem_product.1 hq
            have a' := mem_Ico.1 a
            have b' := mem_Ico.1 b
            simp only at he a' b'
            apply hc.1
            have e1 : x = 1 := by omega
            have e2 : y = 1 := by omega
            rw [← he, e1, e2]
          · have := (mem_filter.1 hm).2.2; omega
        · have := (mem_filter.1 hm).2.2; omega
      have h1 := inn_ge_B' hg h hk hu hsub
      rw [sum_coreB h hi hj, hc4] at h1
      have hw := ww_ge u
      unfold Net at bi bj
      apply hint
      linarith
    · have hR : u ∈ S.Rg i j := mem_filter.2 ⟨hu, by omega, by omega⟩
      have := Net_two hg h hgi hj hR (by rw [hgj]; exact hc.2.1)
      apply hint
      linarith
  · by_cases uj : u j < 2
    · have hR : u ∈ S.Rg j i := mem_filter.2 ⟨hu, by omega, by omega⟩
      have := Net_two hg h.ij hgj hi hR (by rw [hgi, pt_ij h.ij]; exact hc.2.2)
      apply hint
      linarith
    · exact S.gnot (S.down uT ((le3 h).2 ⟨by omega, by omega, by rw [hk]; exact up k⟩))

theorem arith_B {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by nlinarith

theorem Tile.key_B (hT : S.Tile p m) (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1) (hi : 2 ≤ S.g i)
    (hj : 2 ≤ S.g j) : 0 ≤ S.PB i j k ∨ (-4 ≤ S.PB i j k ∧ (S.tau i = 0 ∨ S.tau j = 0)) := by
  classical
  have hI := int_B hg h hk hi hj
  have hN := NRs_nonneg (S := S) h
  have hG := Gk_one h hk
  have bi := Net_base hg h hi hj
  have bj := Net_base hg h.ij hj hi
  set G := (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j)) with hGdef
  have hcard : G.card ≤ 2 := hT.corners_le hg h hk G (filter_subset _ _) fun t ht => by
    obtain ⟨-, a, b⟩ := G_ge h ht
    omega
  have line1 : ∀ t ∈ G, psi3 (t i + 1 - S.g i) ≤ S.wl i j k (t j) := fun t ht => G_line h ht
  have line2 : ∀ t ∈ G, psi3 (t j + 1 - S.g j) ≤ S.wl j i k (t i) := fun t ht => G_line h.ij (by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, h3, h2⟩)
  have gi : (2 : ℤ) ≤ S.g i := by exact_mod_cast hi
  have gj : (2 : ℤ) ≤ S.g j := by exact_mod_cast hj
  have hab := arith_B (a := (S.g i : ℤ) - 1) (b := (S.g j : ℤ) - 1) (by linarith) (by linarith)
  have grow_i : ∀ t ∈ G, S.g j + 1 ≤ t j → 10 * ((S.g i : ℤ) - 1) - 6 ≤ S.Net i j :=
    fun t ht hgr => Net_grown hg h hi hj ht hgr
  have grow_j : ∀ t ∈ G, S.g i + 1 ≤ t i → 10 * ((S.g j : ℤ) - 1) - 6 ≤ S.Net j i :=
    fun t ht hgr => Net_grown hg h.ij hj hi (by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨h1, h3, h2⟩) hgr
  have v0 := psi3_vals
  unfold PB
  set D := ((S.g i : ℤ) - 1) * ((S.g j : ℤ) - 1) with hD
  have hI' : 8 * D - 2 * ((S.g i : ℤ) - 1) - 2 * ((S.g j : ℤ) - 1)
      + S.Net i j + S.Net j i
      ≤ ∑ u ∈ S.inn, ww u - (S.gam i : ℤ) * (6 * S.g i - 4) - (S.gam j : ℤ) * (6 * S.g j - 4) := by
    rw [hD]; linarith
  clear hI
  rcases G.eq_empty_or_nonempty with hG0 | ⟨t, ht⟩
  · rw [hG0, sum_empty] at hG
    left
    linarith
  · obtain ⟨-, t2, t3⟩ := G_ge h ht
    by_cases hone : G = {t}
    · rw [hone, sum_singleton] at hG
      have l1 := line1 t ht
      have l2 := line2 t ht
      by_cases hti : S.g i + 1 ≤ t i
      · have gj' := grow_j t ht hti
        by_cases htj : S.g j + 1 ≤ t j
        · have gi' := grow_i t ht htj
          have := psi3_ge (t i + 1 - S.g i)
          have := psi3_ge (t j + 1 - S.g j)
          left
          linarith
        · have e : t j + 1 - S.g j = 1 := by omega
          rw [e, v0.2.1] at l2
          have := psi3_ge (t i + 1 - S.g i)
          left
          linarith
      · have e : t i + 1 - S.g i = 1 := by omega
        rw [e, v0.2.1] at l1
        by_cases htj : S.g j + 1 ≤ t j
        · have gi' := grow_i t ht htj
          have := psi3_ge (t j + 1 - S.g j)
          left
          linarith
        · have e2 : t j + 1 - S.g j = 1 := by omega
          rw [e2, v0.2.1] at l2
          by_cases hD2 : 2 ≤ D
          · left
            linarith
          · -- the special case
            have hgi : S.g i = 2 := by
              by_contra hne
              have : (3 : ℤ) ≤ S.g i := by omega
              have : 2 ≤ D := by rw [hD]; nlinarith
              exact hD2 this
            have hgj : S.g j = 2 := by
              by_contra hne
              have : (3 : ℤ) ≤ S.g j := by omega
              have : 2 ≤ D := by rw [hD]; nlinarith
              exact hD2 this
            by_cases htau : S.tau i = 1 ∧ S.tau j = 1
            · left
              by_cases hint : 4 ≤ ∑ u ∈ S.inn, ww u - (S.gam i : ℤ) * (6 * S.g i - 4)
                  - (S.gam j : ℤ) * (6 * S.g j - 4)
              · linarith
              · -- the interior has three points
                have hti2 : t i = 2 := by omega
                have htj2 : t j = 2 := by omega
                obtain ⟨tc, tw1, tw2⟩ := mem_filter.1 ht
                have b1 := base_mem hg h hi
                have b2 := base_mem hg h.ij hj
                rw [hgi, hgj] at b1 b2
                rw [pt_ij h.ij] at b2
                have h121 : pt i j 1 2 1 ∈ S.T := (mem_filter.1 b1).1
                have h211 : pt i j 2 1 1 ∈ S.T := (mem_filter.1 b2).1
                have hall := three_points hg h hk hgi hgj hint
                have hmi : ∀ s ∈ S.mx, (∀ l, 1 ≤ s l) → s = pt i j 1 2 1 ∨ s = pt i j 2 1 1 := by
                  intro s hs hp
                  rcases hall s (mem_filter.2 ⟨(S.mem_mx.1 hs).1, hp⟩) with h1 | h1
                  · exfalso
                    have := (S.mem_mx.1 hs).2 _ h121 (by
                      rw [h1]; exact pt_le h _ _ _ le_rfl (by omega) le_rfl)
                    have := congrFun this j
                    rw [h1, pt_j h, pt_j h] at this
                    omega
                  · exact h1
                rw [hti2] at tw1
                rw [htj2] at tw2
                have w1 := W_of_C h tc
                have w2 := W_of_C h.ij tc
                rw [hti2] at w1
                rw [htj2] at w2
                have h7 := hT.specialB hg h hk hgi hgj htau.1 htau.2 h121 h211 hmi ⟨w1, tw1⟩ ⟨w2, tw2⟩
                linarith
            · right
              refine ⟨by linarith, ?_⟩
              have := tau_le (S := S) i
              have := tau_le (S := S) j
              by_contra hc
              push Not at hc
              exact htau ⟨by omega, by omega⟩
    · -- two corners
      obtain ⟨s, hs, hne⟩ : ∃ s ∈ G, s ≠ t := by
        by_contra hc
        push Not at hc
        exact hone (Subset.antisymm (fun x hx => mem_singleton.2 (hc x hx))
          (singleton_subset_iff.2 ht))
      have hpair : G = {t, s} := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ht
          · exact hs
        · rw [card_insert_of_notMem (by rw [mem_singleton]; exact fun he => hne he.symm),
            card_singleton]
          exact hcard
      obtain ⟨-, s2, s3⟩ := G_ge h hs
      have tC := (mem_filter.1 ht).1
      have sC := (mem_filter.1 hs).1
      have hi' : t i ≠ s i := fun he => hne (C_inj h sC tC he.symm)
      have hj' : t j ≠ s j := fun he => hne (C_inj h.ij sC tC he.symm)
      rw [hpair, sum_insert (by rw [mem_singleton]; exact fun he => hne he.symm), sum_singleton] at hG
      have l1 := line1 t ht
      have l2 := line2 t ht
      have l3 := line1 s hs
      have l4 := line2 s hs
      have p1 := psi3_pair (a := t i + 1 - S.g i) (b := s i + 1 - S.g i) (by omega)
      have p2 := psi3_pair (a := t j + 1 - S.g j) (b := s j + 1 - S.g j) (by omega)
      have gr : 10 * ((S.g i : ℤ) - 1) - 6 ≤ S.Net i j
          ∧ 10 * ((S.g j : ℤ) - 1) - 6 ≤ S.Net j i := by
        rcases Nat.lt_or_ge (s i) (t i) with hlt | hge
        · have hanti := C_anti h tC sC hlt
          exact ⟨grow_i s hs (by omega), grow_j t ht (by omega)⟩
        · have hlt : t i < s i := by omega
          have hanti := C_anti h sC tC hlt
          exact ⟨grow_i t ht (by omega), grow_j s hs (by omega)⟩
      left
      linarith [gr.1, gr.2]

end Wilf.Stair

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

theorem pt_one (h : D3 i j k) : pt i j 1 1 1 = fun _ => 1 := by
  apply ext3 h
  · rw [pt_i h]
  · rw [pt_j h]
  · rw [pt_k h]

theorem one_mem (hg : S.Pg) (h : D3 i j k) (hi : 2 ≤ S.g i) : pt i j 1 1 1 ∈ S.T := by
  have := hg.pt_mem h.rot (x := 1) (y := 1) (z := 1) (S.gpos j) (S.gpos k) (by omega)
  rw [pt_one h.rot] at this
  rw [pt_one h]
  exact this

theorem sp_zero (hg : S.Pg) (h : D3 i j k) (hi : 2 ≤ S.g i) : S.sp i = 0 := by
  unfold sp
  rw [ite_eq_right]
  rintro ⟨h1, h3⟩
  have := not_W_tip h (tau_mem h1)
  rw [h3] at this
  exact this (hg.pt_mem h hi (S.gpos j) (S.gpos k))

theorem tpS (hF : S.Full) (h : D3 i j k) (hg : ¬ (S.g j = 1 ∧ S.g k = 1)) :
    2 + 2 * (S.sp i : ℤ) ≤ S.tp i + S.Si i j k
      ∧ (S.tau i = 0 → 10 + 2 * (S.sp i : ℤ) ≤ S.tp i + S.Si i j k) := by
  have h1 := Si_ge hF h hg
  rcases tp_cases hF.ax i with ⟨a, b⟩ | ⟨a, -, b⟩
  · exact ⟨by linarith, fun hc => by omega⟩
  · exact ⟨by linarith, fun _ => by linarith⟩

/-- **Class (1,b,c).** -/
theorem Tile.class_1bc (hT : S.Tile p m) (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1)
    (hi : 2 ≤ S.g i) (hj : 2 ≤ S.g j) (hm13 : 13 ≤ S.T.card) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have hF := hg.full
  have h5 := five hF.ax h
  have hkey := hT.key_B hg h hk hi hj
  rw [Gk_two h.jk hj, Gk_two h.rot hi, ← sum_ww h] at h5
  have e1 := tpS hF h (fun hc => by omega)
  have e2 := tpS hF h.ij (fun hc => by omega)
  have e3 := tpS hF h.rot' (fun hc => by omega)
  have si := sp_zero hg h hi
  have sj := sp_zero hg h.ij hj
  have hs1 : S.sp k ≤ 1 := by unfold sp; split <;> omega
  have hsum : ∑ l, S.sp l = S.sp k := by rw [sum3 h, si, sj]; omega
  refine final_s hF hm13 (s := S.sp k) ?_ (by omega) ?_
  · have := card_le_Kv6 hF fun {a b c} hd => by
      rw [pt_one hd, ← pt_one h]
      exact one_mem hg h hi
    rw [hsum] at this
    exact this
  · rw [si] at e1
    rw [sj] at e2
    push_cast at e1 e2
    have hPB : S.PB i j k = ∑ u ∈ S.inn, ww u - (S.gam i : ℤ) * (6 * S.g i - 4)
      - (S.gam j : ℤ) * (6 * S.g j - 4) + S.Gk i j k + S.NRs i j k := rfl
    rcases hkey with hk0 | ⟨hk4, ht⟩
    · linarith [e1.1, e2.1, e3.1]
    · rcases ht with ht | ht
      · linarith [e1.2 ht, e2.1, e3.1]
      · linarith [e1.1, e2.2 ht, e3.1]

end Wilf.Stair
