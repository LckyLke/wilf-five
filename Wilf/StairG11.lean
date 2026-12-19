module

public import Wilf.StairG10
public import Wilf.StairB3

/-!
# Theorem G: the class (1,1,c), interior points and N lines
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

namespace Cls11

/-- The interior points that are not of the form `(1,1,z)`. -/
def ex (S : Stair) (i j : Fin 3) : Finset V := S.inn.filter fun u => ¬ (u i = 1 ∧ u j = 1)

/-- The net weight of the interior. -/
noncomputable def intw (S : Stair) (k : Fin 3) : ℤ :=
  ∑ u ∈ S.inn, ww u - (S.gam k : ℤ) * (6 * S.g k - 4)

variable (H : S.Cls11 i j k)
include H

theorem top_mem : pt i j 1 1 (S.g k - 1) ∈ S.inn :=
  (mem_inn3 H.h).2 ⟨H.p11 (by have := H.gk; omega), le_rfl, le_rfl, by have := H.gk; omega⟩

theorem inn_lt {u : V} (hu : u ∈ S.inn) : u k < S.g k := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hu
  by_contra hc
  rw [eq_pt H.h u] at h1
  exact H.high (h2 i) (h2 j) (by omega) h1

theorem mg_inn {t : V} (ht : t ∈ S.mg k) : t ∈ S.mx ∧ t ∈ S.inn ∧ t k = S.g k - 1 := by
  obtain ⟨h1, h2⟩ := S.mem_mg.1 ht
  obtain ⟨a, b, c⟩ := S.lg_spec H.h h1 h2
  rw [H.gi] at b
  rw [H.gj] at c
  have := H.gk
  refine ⟨h1, mem_filter.2 ⟨S.mx_mem h1, fun l => ?_⟩, by omega⟩
  rcases H.h.all l with rfl | rfl | rfl <;> omega

/-- **I1.** -/
theorem int_L1 (hL : pt i j 1 1 (S.g k - 1) ∈ S.mx) :
    -4 + 6 * ((ex S i j).card : ℤ) ≤ intw S k := by
  classical
  have hgk := H.gk
  have hd : 1 ≤ S.g k - 1 := by omega
  -- one label at most
  have hmg : S.mg k ⊆ {pt i j 1 1 (S.g k - 1)} := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := H.mg_inn ht
    have hp := (mem_filter.1 h2).2
    rw [mem_singleton]
    refine (S.mem_mx.1 hL).2 t (S.mx_mem h1) ((le3 H.h).2 ⟨?_, ?_, ?_⟩)
    · rw [pt_i H.h]; exact hp i
    · rw [pt_j H.h]; exact hp j
    · rw [pt_k H.h]; omega
  have hgam : S.gam k ≤ 1 := by
    rw [← S.card_mg]
    simpa using card_le_card hmg
  -- the weights
  have hsplit := sum_filter_add_sum_filter_not S.inn (fun u => ¬ (u i = 1 ∧ u j = 1)) (fun u => ww u)
  have h1 : 6 * ((ex S i j).card : ℤ) ≤ ∑ u ∈ ex S i j, ww u := by
    have : ∑ _u ∈ ex S i j, (6 : ℤ) = 6 * ((ex S i j).card : ℤ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [← this]
    refine sum_le_sum fun u hu => ?_
    have hn := (mem_filter.1 hu).2
    rw [ww_eq H.h]
    by_cases a : u i = 1 <;> by_cases b : u j = 1
    · exact absurd ⟨a, b⟩ hn
    · rw [ite_eq_left a, ite_eq_right b]; split <;> norm_num
    · rw [ite_eq_right a, ite_eq_left b]; split <;> norm_num
    · rw [ite_eq_right a, ite_eq_right b]; split <;> norm_num
  have hcol := sum_cols H.h.rot' (S.g k - 1) hd {pt i j 1 1 (S.g k - 1)} (fun v hv => by
    rw [mem_singleton.1 hv, pt_k H.h])
  rw [sum_singleton, pt_i H.h, pt_j H.h, ite_eq_left rfl] at hcol
  have hsub : cols k (S.g k - 1) {pt i j 1 1 (S.g k - 1)}
      ⊆ S.inn.filter fun u => ¬ ¬ (u i = 1 ∧ u j = 1) := by
    intro u hu
    have hin := cols_sub (S := S) (fun v hv => ⟨by rw [mem_singleton.1 hv]; exact H.top_mem, by
      rw [mem_singleton.1 hv, pt_k H.h]⟩) hu
    obtain ⟨v, hv, -, hv3⟩ := mem_cols hu
    rw [mem_singleton] at hv
    refine mem_filter.2 ⟨hin, not_not.2 ⟨?_, ?_⟩⟩
    · rw [hv3 i H.h.2.1, hv, pt_i H.h]
    · rw [hv3 j H.h.2.2, hv, pt_j H.h]
  have h2 := sum_le_sum_of_subset_of_nonneg hsub (f := fun u => ww u)
    fun u _ _ => by have := ww_ge u; linarith
  rw [hcol] at h2
  have hz : ((S.g k - 1 : ℕ) : ℤ) = (S.g k : ℤ) - 1 := by omega
  rw [hz] at h2
  have hgam' : (S.gam k : ℤ) ≤ 1 := by exact_mod_cast hgam
  have hgk' : (2 : ℤ) ≤ S.g k := by exact_mod_cast hgk
  have hex : ∑ u ∈ ex S i j, ww u = ∑ u ∈ S.inn.filter (fun u => ¬ (u i = 1 ∧ u j = 1)), ww u := rfl
  unfold intw
  rw [← hsplit, ← hex]
  nlinarith

/-- **I2.** -/
theorem not_L1 (hL : pt i j 1 1 (S.g k - 1) ∉ S.mx) :
    (pt i j 2 1 (S.g k - 1) ∈ S.T ∨ pt i j 1 2 (S.g k - 1) ∈ S.T) ∧ 0 ≤ intw S k := by
  classical
  have hgk := H.gk
  have hd : 1 ≤ S.g k - 1 := by omega
  have hT := (mem_filter.1 H.top_mem).1
  constructor
  · by_contra hc
    push Not at hc
    refine hL (S.mx_of_succ hT fun l => ?_)
    rcases H.h.all l with rfl | rfl | rfl
    · rw [pt_i H.h, update_i H.h]; exact hc.1
    · rw [pt_j H.h, update_j H.h]; exact hc.2
    · rw [pt_k H.h, update_k H.h]; exact H.high le_rfl le_rfl (by omega)
  · have hnm : pt i j 1 1 (S.g k - 1) ∉ S.mg k := fun hm => hL (H.mg_inn hm).1
    have hY : ∀ v ∈ insert (pt i j 1 1 (S.g k - 1)) (S.mg k), v ∈ S.inn ∧ v k = S.g k - 1 := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact ⟨H.top_mem, pt_k H.h _ _ _⟩
      · exact ⟨(H.mg_inn hv).2.1, (H.mg_inn hv).2.2⟩
    have hcol := sum_cols H.h.rot' (S.g k - 1) hd _ fun v hv => (hY v hv).2
    have hle := sum_le_sum_of_subset_of_nonneg (cols_sub hY) (f := fun u => ww u)
      fun u _ _ => by have := ww_ge u; linarith
    rw [hcol, sum_insert hnm, pt_i H.h, pt_j H.h, ite_eq_left rfl] at hle
    set d : ℤ := ((S.g k - 1 : ℕ) : ℤ) with hdz
    have hd' : 1 ≤ d := by omega
    have hg' : (S.g k : ℤ) = d + 1 := by omega
    -- labels with a coordinate 1
    have one : ∀ a : Fin 3, a ≠ k → ((S.mg k).filter fun t => t a = 1).card ≤ 1 := by
      intro a ha
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      obtain ⟨x3, -, x4⟩ := H.mg_inn x1
      obtain ⟨y3, -, y4⟩ := H.mg_inn y1
      rcases H.h.all a with rfl | rfl | rfl
      · exact S.mx_eq_of H.h.jk x3 y3 (by omega) (by omega)
      · exact S.mx_eq_of H.h.rot x3 y3 (by omega) (by omega)
      · exact absurd rfl ha
    have hsum : ∑ v ∈ S.mg k, (d * (10 - 2 * (if v i = 1 then 1 else 0)
        - 2 * (if v j = 1 then 1 else 0)) - 2) = (S.gam k : ℤ) * (10 * d - 2)
        - 2 * d * (((S.mg k).filter fun t => t i = 1).card : ℤ)
        - 2 * d * (((S.mg k).filter fun t => t j = 1).card : ℤ) := by
      rw [← S.card_mg, card_filter, card_filter]
      push_cast
      rw [mul_sum, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      ring
    rw [hsum] at hle
    have o1 := one i H.h.2.1
    have o2 := one j H.h.2.2
    have g1 : ((S.mg k).filter fun t => t i = 1).card ≤ S.gam k := by
      rw [← S.card_mg]; exact card_filter_le _ _
    have g2 : ((S.mg k).filter fun t => t j = 1).card ≤ S.gam k := by
      rw [← S.card_mg]; exact card_filter_le _ _
    -- a label with both coordinates 1 does not exist
    have g3 : ((S.mg k).filter fun t => t i = 1).card + ((S.mg k).filter fun t => t j = 1).card
        ≤ S.gam k := by
      have hdis : Disjoint ((S.mg k).filter fun t => t i = 1) ((S.mg k).filter fun t => t j = 1) := by
        rw [disjoint_left]
        intro x hx hy
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        have y2 := (mem_filter.1 hy).2
        have x4 := (H.mg_inn x1).2.2
        apply hnm
        have : x = pt i j 1 1 (S.g k - 1) := by
          apply ext3 H.h
          · rw [pt_i H.h, x2]
          · rw [pt_j H.h, y2]
          · rw [pt_k H.h, x4]
        rw [← this]; exact x1
      rw [← card_union_of_disjoint hdis, ← S.card_mg]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    unfold intw
    rw [hg']
    have o1' : (((S.mg k).filter fun t => t i = 1).card : ℤ) ≤ 1 := by exact_mod_cast o1
    have o2' : (((S.mg k).filter fun t => t j = 1).card : ℤ) ≤ 1 := by exact_mod_cast o2
    have g3' : (((S.mg k).filter fun t => t i = 1).card : ℤ)
        + (((S.mg k).filter fun t => t j = 1).card : ℤ) ≤ S.gam k := by exact_mod_cast g3
    have a0 : (0 : ℤ) ≤ (((S.mg k).filter fun t => t i = 1).card : ℤ) := Int.natCast_nonneg _
    have b0 : (0 : ℤ) ≤ (((S.mg k).filter fun t => t j = 1).card : ℤ) := Int.natCast_nonneg _
    clear o1 o2 g3 g1 g2 one hcol hsum
    generalize (((S.mg k).filter fun t => t i = 1).card : ℤ) = a at *
    generalize (((S.mg k).filter fun t => t j = 1).card : ℤ) = b at *
    generalize (S.gam k : ℤ) = n at *
    have hab : a + b ≤ 2 := by linarith
    have e1 : 0 ≤ (n - (a + b)) * (4 * d - 4) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (2 - (a + b)) * (6 * d - 2) := mul_nonneg (by linarith) (by linarith)
    have e3 : 0 ≤ (a + b) * (10 * d - 10) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- `(x,1,1)` in `T` for (A) points. -/
theorem As_inn {x : ℕ} (hx : x ∈ S.As i) : pt i j x 1 1 ∈ S.inn := by
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := (mem_As_iff H.h.ij).1 hx
  refine (mem_inn3 H.h).2 ⟨H.mem.2 ⟨h2, ?_, ?_, ?_⟩, h1, le_rfl, le_rfl⟩
  · have : pt i k x 1 0 ∈ S.T := h3
    rwa [H.eik] at this
  · exact S.mono H.h (H.p11 (by have := H.gk; omega : 1 < S.g k)) (Nat.zero_le _) le_rfl le_rfl
  · have := H.gk; omega

/-- **I3.** -/
theorem As_one (h0 : ex S i j = ∅) : S.As i = {1} := by
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 H.one_mem_As)
  rw [mem_singleton]
  by_contra hne
  have : pt i j x 1 1 ∈ ex S i j := mem_filter.2 ⟨H.As_inn hx, fun hc => by
    rw [pt_i H.h] at hc; exact hne hc.1⟩
  rw [h0] at this
  exact absurd this (notMem_empty _)

/-- **I4.** -/
theorem one_extra (hL : pt i j 1 1 (S.g k - 1) ∈ S.mx) (h1 : (ex S i j).card = 1) :
    3 ≤ S.g k ∧ (∃ u ∈ S.mx, ex S i j = {u} ∧ (u = pt i j 2 1 1 ∨ u = pt i j 1 2 1)) := by
  obtain ⟨u, hu⟩ := card_eq_one.1 h1
  have hmem : u ∈ ex S i j := by rw [hu]; exact mem_singleton_self u
  obtain ⟨huI, hun⟩ := mem_filter.1 hmem
  obtain ⟨huT, hup⟩ := mem_filter.1 huI
  have honly : ∀ v ∈ ex S i j, v = u := fun v hv => by rw [hu] at hv; exact mem_singleton.1 hv
  have hcase : u = pt i j 2 1 1 ∨ u = pt i j 1 2 1 := by
    by_cases ha : u i = 1
    · right
      have hj2 : 2 ≤ u j := by
        have := hup j
        by_contra hc
        exact hun ⟨ha, by omega⟩
      symm
      refine honly _ (mem_filter.2 ⟨(mem_inn3 H.h).2 ⟨S.down huT ((le3 H.h).2 ⟨?_, ?_, ?_⟩),
        le_rfl, by omega, le_rfl⟩, fun hc => ?_⟩)
      · rw [pt_i H.h]; exact hup i
      · rw [pt_j H.h]; exact hj2
      · rw [pt_k H.h]; exact hup k
      · rw [pt_j H.h] at hc; omega
    · left
      have hi2 : 2 ≤ u i := by have := hup i; omega
      symm
      refine honly _ (mem_filter.2 ⟨(mem_inn3 H.h).2 ⟨S.down huT ((le3 H.h).2 ⟨?_, ?_, ?_⟩),
        by omega, le_rfl, le_rfl⟩, fun hc => ?_⟩)
      · rw [pt_i H.h]; exact hi2
      · rw [pt_j H.h]; exact hup j
      · rw [pt_k H.h]; exact hup k
      · rw [pt_i H.h] at hc; omega
  have hmx : u ∈ S.mx := by
    refine S.mx_of_succ huT fun l hl => ?_
    have hin : Function.update u l (u l + 1) ∈ S.inn := by
      refine mem_filter.2 ⟨hl, fun q => ?_⟩
      by_cases hq : q = l
      · subst hq; rw [Function.update_self]; exact Nat.le_add_left _ _
      · rw [Function.update_of_ne hq]; exact hup q
    have hex : Function.update u l (u l + 1) ∈ ex S i j := by
      refine mem_filter.2 ⟨hin, fun hc => ?_⟩
      have key : ∀ q, Function.update u l (u l + 1) q = 1 → u q = 1 := by
        intro q hq
        by_cases h' : q = l
        · subst h'
          rw [Function.update_self] at hq
          have := hup q
          omega
        · rwa [Function.update_of_ne h'] at hq
      exact hun ⟨key i hc.1, key j hc.2⟩
    have := congrFun (honly _ hex) l
    rw [Function.update_self] at this
    omega
  refine ⟨?_, u, hmx, hu, hcase⟩
  by_contra hc
  have hgk := H.gk
  have e : S.g k - 1 = 1 := by omega
  rw [e] at hL
  have hle : pt i j 1 1 1 ≤ u := (le3 H.h).2
    ⟨by rw [pt_i H.h]; exact hup i, by rw [pt_j H.h]; exact hup j, by rw [pt_k H.h]; exact hup k⟩
  have := (S.mem_mx.1 hL).2 u huT hle
  apply hun
  rw [this, pt_i H.h, pt_j H.h]
  exact ⟨rfl, rfl⟩

omit H in
/-- **Packing**: all inner corners of all slices are congruent to different axis points. -/
theorem _root_.Wilf.Stair.Tile.pack (hT : S.Tile p m) (h : D3 i j k) (X : Finset V)
    (hX : ∀ r ∈ X, r ∉ S.T ∧ 1 ≤ r i ∧ 1 ≤ r j ∧ Function.update r i (r i - 1) ∈ S.T
      ∧ Function.update r j (r j - 1) ∈ S.T) : X.card ≤ S.ax k := by
  classical
  have key : ∀ r ∈ X, ∃ a, a < S.ax k ∧ wt p (av k a) % m = wt p r % m := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX r hr
    exact hT.inner h h1 h2 h3 h4 h5
  choose! f hf using key
  have := card_le_card_of_injOn f (s := X) (t := range (S.ax k))
    (fun r hr => mem_coe.2 (mem_range.2 (hf r hr).1)) (fun r hr s hs he => by
      obtain ⟨-, r2⟩ := hf r hr
      obtain ⟨-, s2⟩ := hf s hs
      obtain ⟨-, a1, -, a2, -⟩ := hX r hr
      obtain ⟨-, b1, -, b2, -⟩ := hX s hs
      refine hT.eq_of_pred (i := i) a1 b1 a2 b2 ?_
      rw [← r2, ← s2, he])
  rwa [card_range] at this

end Cls11

end Wilf.Stair
