module

public import Wilf.StairCount

/-!
# Payments of the lines
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf

theorem d3c (i : Fin 3) : D3 i (i + 1) (i + 2) := by revert i; decide
theorem d3d (i : Fin 3) : D3 i (i + 2) (i + 1) := by revert i; decide

namespace Stair

variable (S : Stair) {i j k : Fin 3}

/-- Excess height. -/
def h1 (u : V) : ℕ := S.ht u - 1

/-- The end of the line through `u` in direction `i`. -/
def tv (i : Fin 3) (u : V) : V :=
  pt i (i + 1) (S.ln i (i + 1) (u (i + 1)) (u (i + 2)) - 1) (u (i + 1)) (u (i + 2))

theorem tv_pt (h : D3 i j k) (x y z : ℕ) :
    S.tv i (pt i j x y z) = pt i j (S.ln i j y z - 1) y z := by
  have : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1) := by
    unfold D3 at h; revert i j k; decide
  unfold tv
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [pt_j h, pt_k h]
  · rw [pt_k h, pt_j h, pt_jk (d3c i), S.ln_swap (d3c i)]

/-- The sum of the excess heights of all line ends. -/
def H : ℕ := ∑ u ∈ S.T, ∑ i, S.h1 (S.tv i u)

/-- The end of the line through `c e_j` in direction `i`. -/
def en (i j : Fin 3) (c : ℕ) : V := pt i j (S.n i j c - 1) c 0

theorem sum_layer0 (h : D3 i j k) (F : V → ℕ) :
    ∑ u ∈ S.T.filter (fun u => u k = 0 ∧ 1 ≤ u j), F u
      = ∑ c ∈ Ico 1 (S.ax j), ∑ x ∈ range (S.n i j c), F (pt i j x c 0) := by
  rw [sum_sigma']
  refine sum_nbij' (fun u => (⟨u j, u i⟩ : Σ _ : ℕ, ℕ)) (fun p => pt i j p.2 p.1 0) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨huT, hk, hl⟩ := mem_filter.1 hu
    simp only [mem_sigma, mem_Ico, mem_range]
    refine ⟨⟨hl, S.coord_lt_ax huT j⟩, ?_⟩
    unfold n
    rw [S.lt_ln h, ← hk, ← eq_pt h u]
    exact huT
  · intro p hp
    simp only [mem_sigma, mem_Ico, mem_range] at hp
    obtain ⟨⟨h1, -⟩, h2⟩ := hp
    refine mem_filter.2 ⟨(S.lt_ln h).1 h2, pt_k h _ _ _, ?_⟩
    rw [pt_j h]; exact h1
  · intro u hu
    obtain ⟨-, hk, -⟩ := mem_filter.1 hu
    simp only
    rw [← hk]
    exact (eq_pt h u).symm
  · intro p _
    simp only [pt_i h, pt_j h]
  · intro u hu
    obtain ⟨-, hk, -⟩ := mem_filter.1 hu
    simp only
    rw [← hk, ← eq_pt h u]

/-- The contribution of the lines of one family to `H`. -/
theorem sum_family (h : D3 i j k) :
    ∑ u ∈ S.T.filter (fun u => u k = 0 ∧ 1 ≤ u j), S.h1 (S.tv i u)
      = ∑ c ∈ Ico 1 (S.ax j), S.n i j c * S.h1 (S.en i j c) := by
  rw [S.sum_layer0 h]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_congr rfl (g := fun _ => S.h1 (S.en i j c)) fun x _ => by
    rw [S.tv_pt h]; rfl, sum_const, card_range, smul_eq_mul]

/-- For one direction: the two families of lines and the plane-interior points are disjoint. -/
theorem dir_bound (h : D3 i j k) :
    ∑ c ∈ Ico 1 (S.ax j), S.n i j c * S.h1 (S.en i j c)
      + ∑ c ∈ Ico 1 (S.ax k), S.n i k c * S.h1 (S.en i k c)
      + ∑ u ∈ S.pl i, S.h1 (S.tv i u) ≤ ∑ u ∈ S.T, S.h1 (S.tv i u) := by
  classical
  rw [← S.sum_family h, ← S.sum_family h.jk]
  have d1 : Disjoint (S.T.filter fun u => u k = 0 ∧ 1 ≤ u j)
      (S.T.filter fun u => u j = 0 ∧ 1 ≤ u k) := by
    rw [disjoint_left]
    intro u hu hu'
    have a := (mem_filter.1 hu).2.1
    have b := (mem_filter.1 hu').2.2
    omega
  have d2 : Disjoint (S.T.filter (fun u => u k = 0 ∧ 1 ≤ u j)
      ∪ S.T.filter fun u => u j = 0 ∧ 1 ≤ u k) (S.pl i) := by
    rw [disjoint_left]
    intro u hu hu'
    have b := (mem_filter.1 hu').2.2
    have b1 := b j h.1.symm
    have b2 := b k h.2.1.symm
    rcases mem_union.1 hu with hu | hu
    · have := (mem_filter.1 hu).2.1; omega
    · have := (mem_filter.1 hu).2.1; omega
  rw [← sum_union d1, ← sum_union d2]
  refine sum_le_sum_of_subset ?_
  intro u hu
  rcases mem_union.1 hu with hu | hu
  · rcases mem_union.1 hu with hu | hu
    · exact (mem_filter.1 hu).1
    · exact (mem_filter.1 hu).1
  · exact (mem_filter.1 hu).1

/-- The pay of the plane-interior points of a line. -/
def om (i j k : Fin 3) (c : ℕ) : ℕ := ∑ x ∈ Ico 1 (S.n i j c), S.h1 (S.tv k (pt i j x c 0))

theorem sum_om (h : D3 i j k) :
    ∑ c ∈ Ico 1 (S.ax j), S.om i j k c = ∑ u ∈ S.pl k, S.h1 (S.tv k u) := by
  have := S.sum_layer h (fun u => S.h1 (S.tv k u)) 0
  rw [pl, this]
  rfl

open Classical in
/-- The payment of a line, for an arbitrary set `R` of realized lines. -/
noncomputable def pay (R : Fin 3 → Fin 3 → ℕ → Prop) (i j k : Fin 3) (c : ℕ) : ℕ :=
  2 * (if R i j c then 0 else S.n i j c) + 2 * (S.n i j c * S.h1 (S.en i j c)) + S.om i j k c

open Classical in
/-- **Lemma 3**: the payments of all lines are at most `2H + 2Λ`. -/
theorem lemma3 (R : Fin 3 → Fin 3 → ℕ → Prop) :
    ∑ j, ∑ c ∈ Ico 1 (S.ax j), (S.pay R (j + 1) j (j + 2) c + S.pay R (j + 2) j (j + 1) c)
      ≤ 2 * S.H + 2 * ∑ j, ∑ c ∈ Ico 1 (S.ax j), ((if R (j + 1) j c then 0 else S.n (j + 1) j c)
          + (if R (j + 2) j c then 0 else S.n (j + 2) j c)) := by
  have hH : S.H = ∑ i, ∑ u ∈ S.T, S.h1 (S.tv i u) := sum_comm
  have hd := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => S.dir_bound (d3c i)
  rw [← hH] at hd
  have e1 : ∀ j : Fin 3, ∑ c ∈ Ico 1 (S.ax j), (S.pay R (j + 1) j (j + 2) c
      + S.pay R (j + 2) j (j + 1) c)
      = 2 * ∑ c ∈ Ico 1 (S.ax j), ((if R (j + 1) j c then 0 else S.n (j + 1) j c)
          + (if R (j + 2) j c then 0 else S.n (j + 2) j c))
        + 2 * (∑ c ∈ Ico 1 (S.ax j), S.n (j + 1) j c * S.h1 (S.en (j + 1) j c)
          + ∑ c ∈ Ico 1 (S.ax j), S.n (j + 2) j c * S.h1 (S.en (j + 2) j c))
        + (∑ u ∈ S.pl (j + 2), S.h1 (S.tv (j + 2) u)
          + ∑ u ∈ S.pl (j + 1), S.h1 (S.tv (j + 1) u)) := by
    intro j
    rw [← S.sum_om (d3a j), ← S.sum_om (d3b j)]
    simp only [pay, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    ring
  rw [sum_congr rfl fun j _ => e1 j, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [Fin.sum_univ_three] at hd ⊢
  have : (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 2 = 1 ∧ (0 : Fin 3) + 1 = 1
    ∧ (1 : Fin 3) + 1 = 2 ∧ (2 : Fin 3) + 1 = 0 := by decide
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := this
  simp only [b1, b2, b3, b4, b5, b6] at hd ⊢
  omega

/-! ## Lower bounds for the payments -/

/-- A free point is its own end in the third direction, and it has the rest of the line above. -/
theorem h1_free (h : D3 i j k) {x c : ℕ} (hx : x < S.n i j c) (hxi : S.xi i j c ≤ x) :
    S.n i j c - 2 - x ≤ S.h1 (S.tv k (pt i j x c 0)) := by
  have hmem : pt i j x c 0 ∈ S.T := (S.lt_ln h).1 hx
  have hn : pt i j x c 1 ∉ S.T := fun hcon => by
    have := (S.lt_ln h).2 hcon
    unfold xi at hxi
    omega
  have e : ∀ z, pt k i z x c = pt i j x c z := fun z => by rw [pt_jk h, pt_ij h.jk]
  have hl : S.ln k i x c = 1 := by
    have a1 : 0 < S.ln k i x c := (S.lt_ln h.rot').2 (by rw [e]; exact hmem)
    have a2 : ¬ 1 < S.ln k i x c := fun hlt => hn (by
      rw [← e]; exact (S.lt_ln h.rot').1 hlt)
    omega
  have htv : S.tv k (pt i j x c 0) = pt i j x c 0 := by
    rw [← e 0, S.tv_pt h.rot', hl]
  rw [htv]
  have hend : pt i j (S.n i j c - 1) c 0 ∈ S.T := (S.lt_ln h).1 (by unfold n at hx ⊢; omega)
  have := S.le_ht hend (pt_le h x c 0 (by omega : x ≤ S.n i j c - 1) le_rfl le_rfl)
  rw [sum3 h, pt_i h, pt_i h, pt_j h, pt_j h, pt_k h, pt_k h] at this
  unfold h1
  omega

/-- `C2 n = n (n-1) / 2`, as a sum. -/
def C2 (n : ℕ) : ℕ := ∑ x ∈ range n, x

theorem C2_succ (n : ℕ) : C2 (n + 1) = C2 n + n := sum_range_succ _ _

/-- (5b) The free points of a line pay at least `C2`. -/
theorem om_ge (h : D3 i j k) (c : ℕ) :
    C2 (S.n i j c - 1 - max 1 (S.xi i j c)) ≤ S.om i j k c := by
  set s := max 1 (S.xi i j c) with hs
  have hsub : Ico s (S.n i j c) ⊆ Ico 1 (S.n i j c) := fun x hx => by
    rw [mem_Ico] at hx ⊢
    have := le_max_left 1 (S.xi i j c)
    omega
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  refine le_trans ?_ (sum_le_sum fun x hx => S.h1_free h (mem_Ico.1 hx).2
    ((le_max_right 1 (S.xi i j c)).trans (mem_Ico.1 hx).1))
  -- the sum of `n - 2 - x` over `x ∈ [s, n)` contains `0 + 1 + … + (n - 2 - s)`
  unfold C2
  have : ∑ x ∈ range (S.n i j c - 1 - s), x
      = ∑ x ∈ Ico s (S.n i j c - 1), (S.n i j c - 2 - x) := by
    refine sum_nbij' (fun x => S.n i j c - 2 - x) (fun x => S.n i j c - 2 - x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have := mem_range.1 hx
      rw [mem_Ico]; omega
    · intro x hx
      have := mem_Ico.1 hx
      rw [mem_range]; omega
    · intro x hx
      have := mem_range.1 hx
      omega
    · intro x hx
      have := mem_Ico.1 hx
      omega
    · intro x hx
      have := mem_range.1 hx
      omega
  rw [this]
  refine sum_le_sum_of_subset fun x hx => ?_
  rw [mem_Ico] at hx ⊢
  omega

end Stair
end Wilf
