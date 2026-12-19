module

public import Wilf.StairG5

/-!
# Theorem G: elements of multiplicity 5, the class with all `g_i ≥ 2`
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3}

/-- All predecessors of `g` are in `T`. -/
def Pg (S : Stair) : Prop := ∀ l, Function.update S.g l (S.g l - 1) ∈ S.T

theorem Pg.pt_mem (hg : S.Pg) (h : D3 i j k) {x y z : ℕ} (hx : x ≤ S.g i) (hy : y ≤ S.g j)
    (hz : z + 1 ≤ S.g k) : pt i j x y z ∈ S.T := by
  have := hg k
  rw [upd_pt_k h] at this
  exact S.mono h this hx hy (by omega)

theorem Pg.full (hg : S.Pg) : S.Full := by
  intro i j hij
  obtain ⟨k, h⟩ : ∃ k, D3 i j k := by
    have key : ∀ i j : Fin 3, i ≠ j → ∃ k, D3 i j k := by unfold D3; decide
    exact key i j hij
  exact hg.pt_mem h (S.gpos i) (S.gpos j) (S.gpos k)

theorem Full.ax (hF : S.Full) (l : Fin 3) : 2 ≤ S.ax l := by
  have h := d3c l
  have : pt (l + 1) l 0 1 0 ∈ S.T := by
    have h1 : pt l (l + 1) 1 1 0 ∈ S.T := hF l (l + 1) h.1
    rw [pt_ij h] at h1
    exact S.mono h.ij h1 (Nat.zero_le _) le_rfl le_rfl
  exact (S.lt_ax h.ij).2 this

/-- 1 if the last point of the axis is `2 e_i` and maximal. -/
def sp (S : Stair) (i : Fin 3) : ℕ := if S.tau i = 1 ∧ S.ax i = 3 then 1 else 0

/-- Elements of multiplicity 5 are tips `2 e_i`, if `(1,1,1) ∈ T`. -/
theorem card_le_Kv6 (hF : S.Full) (h1 : ∀ {i j k : Fin 3}, D3 i j k → pt i j 1 1 1 ∈ S.T) :
    S.mx.card ≤ S.Kv 6 + ∑ i, S.sp i := by
  classical
  have hsp := card_filter_add_card_filter_not (s := S.mx) (fun t => 6 ≤ mu t)
  have hKv : S.Kv 6 = (S.mx.filter fun t => 6 ≤ mu t).card := rfl
  have hle : (S.mx.filter fun t => ¬ 6 ≤ mu t).card ≤ ∑ i, S.sp i := by
    have hsub : (S.mx.filter fun t => ¬ 6 ≤ mu t)
        ⊆ (univ.filter fun i : Fin 3 => S.tau i = 1 ∧ S.ax i = 3).image fun i => av i 2 := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      have h5 : 5 ≤ mu t := by
        have := Kv_five hF (v := 5) le_rfl
        unfold Kv at this
        have hf := filter_card_eq this
        exact hf t ht1
      have hm5 : mu t = 5 := by omega
      -- no two coordinates are positive
      have hno : ∀ {i j k : Fin 3}, D3 i j k → ¬ (1 ≤ t i ∧ 1 ≤ t j) := by
        rintro i j k h ⟨a, b⟩
        have hmu := mu_eq h t
        have hle : t ≤ pt i j 1 1 1 := (le3 h).2
          ⟨by rw [pt_i h]; omega, by rw [pt_j h]; omega, by rw [pt_k h]; omega⟩
        have := (S.mem_mx.1 ht1).2 _ (h1 h) hle
        have := congrFun this k
        rw [pt_k h] at this
        omega
      obtain ⟨a, ha⟩ : ∃ a : Fin 3, 1 ≤ t a := by
        by_contra hc
        push Not at hc
        have hmu := mu_eq (d3c 0) t
        have := hc 0
        have := hc (0 + 1)
        have := hc (0 + 2)
        omega
      have h := d3c a
      have hj : t (a + 1) = 0 := by
        by_contra hc
        exact hno h ⟨ha, by omega⟩
      have hk : t (a + 2) = 0 := by
        by_contra hc
        exact hno h.jk ⟨ha, by omega⟩
      have hmu := mu_eq h t
      have ha2 : t a = 2 := by omega
      have e : t = av a 2 := by
        rw [av_eq h]
        apply ext3 h
        · rw [pt_i h, ha2]
        · rw [pt_j h, hj]
        · rw [pt_k h, hk]
      have hl : 2 + 1 = S.ax a := by
        refine S.last_of_mx h.ij (c := 2) ?_
        rw [← pt_ij h, ← av_eq h, ← e]
        exact ht1
      refine mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, ?_, hl.symm⟩, e.symm⟩
      unfold tau
      rw [← hl]
      show (if av a 2 ∈ S.mx then 1 else 0) = 1
      rw [ite_eq_left (e ▸ ht1)]
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_filter]
    exact le_of_eq (sum_congr rfl fun i _ => rfl)
  omega

/-- The axis of a tip `2 e_i` has no corner of its type. -/
theorem sp_Cc (hF : S.Full) (h : D3 i j k) (hs : S.sp i = 1) : S.Cc k i = ∅ := by
  unfold sp at hs
  split at hs
  · rename_i h12
    obtain ⟨h1, h2⟩ := h12
    have htip : av i (S.ax i - 1) ∈ S.mx := by
      unfold tau at h1
      by_contra hc
      rw [ite_eq_right hc] at h1
      omega
    have hW := not_W_tip h htip
    rw [h2] at hW
    refine eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨hC, hk⟩ := mem_filter.1 ht
    have hlt := mem_Ico.1 (C_lt_ax h hC)
    have : t i = 2 := by
      by_contra hne
      have : t i = 1 := by omega
      rw [this] at hk
      exact hk (hF i k h.2.1)
    have := W_of_C h hC
    rw [‹t i = 2›] at this
    exact hW this
  · omega

theorem Si_ge (hF : S.Full) (h : D3 i j k) (hg : ¬ (S.g j = 1 ∧ S.g k = 1)) :
    -2 + 2 * (S.sp i : ℤ) ≤ S.Si i j k := by
  have h1 := lemS hF h hg
  by_cases hs : S.sp i = 1
  · have a := sp_Cc hF h hs
    have b := sp_Cc hF h.jk hs
    have := h1.2 (by rw [a]; simp) (by rw [b]; simp)
    rw [hs]; push_cast; linarith
  · have : S.sp i = 0 := by unfold sp at hs ⊢; split <;> simp_all
    rw [this]; push_cast; linarith [h1.1]

theorem gridsum (k : Fin 3) (hg : 2 ≤ S.g k) : (S.gam k : ℤ) * (6 * S.g k - 4) - 2
    ≤ 6 * ((S.grid (k + 1) (k + 2) k).card : ℤ) := by
  have hc := S.card_grid (d3c k).rot
  have hp := card_pairs (k + 1) (S.mg k)
  rw [S.card_mg] at hp
  have hV : (S.gam k * S.gam k + S.gam k) * (S.g k - 1)
      ≤ 2 * (S.grid (k + 1) (k + 2) k).card := by
    rw [hc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hp
  obtain ⟨d, hd⟩ : ∃ d, S.g k = d + 2 := ⟨S.g k - 2, by omega⟩
  rw [hd] at hV ⊢
  generalize (S.grid (k + 1) (k + 2) k).card = G at hV ⊢
  generalize S.gam k = n at hV ⊢
  have e : d + 2 - 1 = d + 1 := by omega
  rw [e] at hV
  zify at hV
  push_cast
  rcases n with _ | _ | n
  · push_cast at hV ⊢; nlinarith
  · push_cast at hV ⊢; nlinarith
  · push_cast at hV ⊢
    have h1 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have h2 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h1, mul_nonneg (mul_nonneg h1 h1) h2]

/-- Interior points outside of all grids. -/
theorem core_card (hg : S.Pg) (h2 : ∀ l, 2 ≤ S.g l) :
    4 + ∑ k, (S.grid (k + 1) (k + 2) k).card ≤ S.inn.card := by
  classical
  have hd : ∀ k : Fin 3, D3 (k + 1) (k + 2) k := fun k => (d3c k).rot
  have h := d3c 0
  set i := (0 : Fin 3)
  set j := (0 : Fin 3) + 1
  set k := (0 : Fin 3) + 2
  set core : Finset V := {pt i j 1 1 1, pt i j (S.g i) 1 1, pt i j 1 (S.g j) 1, pt i j 1 1 (S.g k)}
    with hcore
  have g1 := h2 i
  have g2 := h2 j
  have g3 := h2 k
  have hcard : core.card = 4 := by
    rw [hcore]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · rw [mem_singleton]
      intro he
      have := congrFun he j
      rw [pt_j h, pt_j h] at this
      omega
    · rw [mem_insert, mem_singleton]
      rintro (he | he)
      · have := congrFun he i
        rw [pt_i h, pt_i h] at this
        omega
      · have := congrFun he i
        rw [pt_i h, pt_i h] at this
        omega
    · rw [mem_insert, mem_insert, mem_singleton]
      rintro (he | he | he)
      · have := congrFun he i
        rw [pt_i h, pt_i h] at this
        omega
      · have := congrFun he j
        rw [pt_j h, pt_j h] at this
        omega
      · have := congrFun he k
        rw [pt_k h, pt_k h] at this
        omega
  have hin : ∀ {x y z : ℕ}, 1 ≤ x → 1 ≤ y → 1 ≤ z → pt i j x y z ∈ S.T → pt i j x y z ∈ S.inn := by
    intro x y z hx hy hz hT
    refine mem_filter.2 ⟨hT, fun l => ?_⟩
    rcases h.all l with rfl | rfl | rfl
    · rw [pt_i h]; exact hx
    · rw [pt_j h]; exact hy
    · rw [pt_k h]; exact hz
  have hsub : core ⊆ S.inn := by
    intro u hu
    rw [hcore] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hin le_rfl le_rfl le_rfl (hg.pt_mem h (by omega) (by omega) (by omega))
    · exact hin (by omega) le_rfl le_rfl (hg.pt_mem h le_rfl (by omega) (by omega))
    · exact hin le_rfl (by omega) le_rfl (hg.pt_mem h (by omega) le_rfl (by omega))
    · refine hin le_rfl le_rfl (by omega) ?_
      have := hg.pt_mem h.rot' (x := S.g k) (y := 1) (z := 1) le_rfl (by omega) (by omega)
      rw [pt_jk h, pt_ij h.jk]
      exact this
  have hdisj : ∀ k ∈ (univ : Finset (Fin 3)), ∀ l ∈ (univ : Finset (Fin 3)), k ≠ l →
      Disjoint (S.grid (k + 1) (k + 2) k) (S.grid (l + 1) (l + 2) l) := by
    intro k _ l _ hkl
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨-, a1, -, -, -⟩ := S.mem_grid (hd k) hv
    obtain ⟨-, -, b2, b3, -⟩ := S.mem_grid (hd l) hv'
    rcases (hd l).all k with h | h | h
    · rw [h] at a1; omega
    · rw [h] at a1; omega
    · exact hkl h
  have hdisj2 : Disjoint core (univ.biUnion fun k => S.grid (k + 1) (k + 2) k) := by
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨l, -, hl⟩ := mem_biUnion.1 hv
    obtain ⟨-, -, b2, b3, -⟩ := S.mem_grid (hd l) hl
    rw [hcore] at hu
    simp only [mem_insert, mem_singleton] at hu
    have hne : (l + 1) ≠ (l + 2) := (hd l).1
    -- two different coordinates are at least 2, but each core point has at most one
    have key : ∀ a b : Fin 3, a ≠ b → S.g a ≤ u a → S.g b ≤ u b → False := by
      intro a b hab ha hb
      have ga := h2 a
      have gb := h2 b
      rcases hu with rfl | rfl | rfl | rfl <;>
        rcases h.all a with rfl | rfl | rfl <;> rcases h.all b with rfl | rfl | rfl <;>
        simp only [pt_i h, pt_j h, pt_k h] at ha hb <;> first | omega
    exact key _ _ hne b2 b3
  rw [← card_biUnion hdisj, ← hcard, ← card_union_of_disjoint hdisj2]
  refine card_le_card fun v hv => ?_
  rcases mem_union.1 hv with h' | h'
  · exact hsub h'
  · obtain ⟨k, -, hk⟩ := mem_biUnion.1 h'
    exact (S.mem_grid (hd k) hk).1

/-- **Class all `g_i ≥ 2`.** -/
theorem class_two (hg : S.Pg) (h2 : ∀ l, 2 ≤ S.g l) (hm13 : 13 ≤ S.T.card) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have hF := hg.full
  have h := d3c 0
  have h5 := five hF.ax h
  have c := core_card hg h2
  have i1 := S.in1_le
  rw [sum3 h fun k => (S.in1 k).card] at i1
  have gs0 := gridsum (S := S) 0 (h2 0)
  have gs1 := gridsum (S := S) (0 + 1) (h2 _)
  have gs2 := gridsum (S := S) (0 + 2) (h2 _)
  rw [sum3 h fun k => (S.grid (k + 1) (k + 2) k).card] at c
  rw [Gk_two h (h2 _), Gk_two h.jk (h2 _), Gk_two h.rot (h2 _)] at h5
  have n := NRs_nonneg (S := S) h
  have s0 := (lemS hF h (fun hc => by have := h2 (0 + 1); omega)).1
  have s1 := (lemS hF h.ij (fun hc => by have := h2 0; omega)).1
  have s2 := (lemS hF h.rot' (fun hc => by have := h2 0; omega)).1
  have t : ∀ l, 4 ≤ S.tp l := fun l => by
    rcases tp_cases hF.ax l with ⟨-, h⟩ | ⟨-, -, h⟩ <;> linarith
  have t0 := t 0
  have t1 := t (0 + 1)
  have t2 := t (0 + 2)
  have hsp : ∑ l, S.sp l = 0 := by
    refine sum_eq_zero fun l _ => ?_
    unfold sp
    rw [ite_eq_right]
    rintro ⟨h1, h3⟩
    have hl := d3c l
    have htip : av l (S.ax l - 1) ∈ S.mx := by
      unfold tau at h1
      by_contra hc
      rw [ite_eq_right hc] at h1
      omega
    have := not_W_tip hl htip
    rw [h3] at this
    exact this (hg.pt_mem hl (h2 _) (S.gpos _) (S.gpos _))
  refine final_s hF hm13 (s := 0) ?_ (by omega) ?_
  · have := card_le_Kv6 hF fun {i j k} hd => hg.pt_mem hd (S.gpos i) (S.gpos j) (h2 k)
    rw [hsp] at this
    exact this
  · have z1 : ((S.grid (0 + 1) (0 + 2) 0).card : ℤ) + (S.grid (0 + 1 + 1) (0 + 1 + 2) (0 + 1)).card
        + (S.grid (0 + 2 + 1) (0 + 2 + 2) (0 + 2)).card + 4 ≤ S.inn.card := by
      have := c
      zify at this
      linarith
    have z2 : ((S.in1 0).card : ℤ) + (S.in1 (0 + 1)).card + (S.in1 (0 + 2)).card
        ≤ 2 * S.inn.card + 1 := by exact_mod_cast i1
    push_cast
    linarith

end Wilf.Stair
