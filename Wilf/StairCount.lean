module

public import Wilf.Stair

/-!
# Counting points of a staircase by lines
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf

theorem d3a (j : Fin 3) : D3 (j + 1) j (j + 2) := by revert j; decide
theorem d3b (j : Fin 3) : D3 (j + 2) j (j + 1) := by revert j; decide

namespace Stair

variable (S : Stair) {i j k : Fin 3}

/-- The number of points on the axis `j`, including 0. -/
def ax (j : Fin 3) : ℕ := S.ln j (j + 1) 0 0

theorem ax_eq (h : D3 i j k) : S.ax j = S.ln j i 0 0 := by
  have : i = j + 1 ∨ i = j + 2 := by
    unfold D3 at h; revert i j k; decide
  rcases this with rfl | rfl
  · rfl
  · exact S.ln_swap (d3a j).ij 0 0

theorem lt_ax (h : D3 i j k) {c : ℕ} : c < S.ax j ↔ pt i j 0 c 0 ∈ S.T := by
  rw [S.ax_eq h, S.lt_ln h.ij, pt_ij h]

theorem coord_lt_ax {u : V} (hu : u ∈ S.T) (j : Fin 3) : u j < S.ax j := by
  have h := d3a j
  rw [S.lt_ax h]
  rw [eq_pt h u] at hu
  exact S.mono h hu (Nat.zero_le _) le_rfl (Nat.zero_le _)

/-- Points on the line in direction `i` through `c e_j`. -/
def n (i j : Fin 3) (c : ℕ) : ℕ := S.ln i j c 0

/-- Points on that line that stay in `T` after one step in the third direction. -/
def xi (i j : Fin 3) (c : ℕ) : ℕ := S.ln i j c 1

theorem xi_le_n (h : D3 i j k) (c : ℕ) : S.xi i j c ≤ S.n i j c :=
  S.ln_anti h le_rfl (Nat.zero_le _)

theorem n_pos (h : D3 i j k) {c : ℕ} (hc : c < S.ax j) : 1 ≤ S.n i j c :=
  (S.lt_ln h).2 ((S.lt_ax h).1 hc)

/-- The number of free points of a line. -/
def fr (i j : Fin 3) (c : ℕ) : ℕ := (S.n i j c - 1) - (S.xi i j c - 1)

/-- Plane-interior points with zero coordinate `k`. -/
def pl (k : Fin 3) : Finset V := S.T.filter fun u => u k = 0 ∧ ∀ l, l ≠ k → 1 ≤ u l

/-- Interior points. -/
def inn : Finset V := S.T.filter fun u => ∀ l, 1 ≤ u l

/-- Interior points with coordinate `k` equal to 1. -/
def in1 (k : Fin 3) : Finset V := S.T.filter fun u => u k = 1 ∧ ∀ l, l ≠ k → 1 ≤ u l

/-- Nonzero points on the axis `j`. -/
def axp (j : Fin 3) : Finset V := S.T.filter fun u => 1 ≤ u j ∧ ∀ l, l ≠ j → u l = 0

/-- Sums over a layer as sums over lines. -/
theorem sum_layer (h : D3 i j k) (F : V → ℕ) (z : ℕ) :
    ∑ u ∈ S.T.filter (fun u => u k = z ∧ ∀ l, l ≠ k → 1 ≤ u l), F u
      = ∑ c ∈ Ico 1 (S.ax j), ∑ x ∈ Ico 1 (S.ln i j c z), F (pt i j x c z) := by
  rw [sum_sigma']
  refine sum_nbij' (fun u => (⟨u j, u i⟩ : Σ _ : ℕ, ℕ)) (fun p => pt i j p.2 p.1 z) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨huT, hk, hl⟩ := mem_filter.1 hu
    simp only [mem_sigma, mem_Ico]
    refine ⟨⟨hl j h.2.2, S.coord_lt_ax huT j⟩, hl i h.2.1, ?_⟩
    rw [S.lt_ln h, ← hk, ← eq_pt h u]
    exact huT
  · intro p hp
    simp only [mem_sigma, mem_Ico] at hp
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hp
    refine mem_filter.2 ⟨(S.lt_ln h).1 h3, pt_k h _ _ _, fun l hl => ?_⟩
    rcases h.all l with rfl | rfl | rfl
    · rw [pt_i h]; exact h2
    · rw [pt_j h]; exact h1
    · exact absurd rfl hl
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

theorem card_pl (h : D3 i j k) :
    (S.pl k).card = ∑ c ∈ Ico 1 (S.ax j), (S.n i j c - 1) := by
  have := S.sum_layer h (fun _ => 1) 0
  rw [← card_eq_sum_ones] at this
  simpa [pl, n] using this

theorem card_in1 (h : D3 i j k) :
    (S.in1 k).card = ∑ c ∈ Ico 1 (S.ax j), (S.xi i j c - 1) := by
  have := S.sum_layer h (fun _ => 1) 1
  rw [← card_eq_sum_ones] at this
  simpa [in1, xi] using this

theorem card_axp (j : Fin 3) : (S.axp j).card = S.ax j - 1 := by
  have h := d3a j
  have : (S.axp j).card = (Ico 1 (S.ax j)).card := by
    refine card_nbij' (fun u => u j) (fun c => pt (j + 1) j 0 c 0) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨huT, h1, -⟩ := mem_filter.1 hu
      simp only [coe_Ico, Set.mem_Ico]
      exact ⟨h1, S.coord_lt_ax huT j⟩
    · intro c hc
      simp only [coe_Ico, Set.mem_Ico] at hc
      refine mem_coe.2 (mem_filter.2 ⟨(S.lt_ax h).1 hc.2, ?_, fun l hl => ?_⟩)
      · show 1 ≤ pt (j + 1) j 0 c 0 j
        rw [pt_j h]; exact hc.1
      · rcases h.all l with rfl | rfl | rfl
        · exact pt_i h _ _ _
        · exact absurd rfl hl
        · exact pt_k h _ _ _
    · intro u hu
      obtain ⟨-, -, h0⟩ := mem_filter.1 hu
      simp only
      apply ext3 h
      · rw [pt_i h, h0 _ h.1]
      · rw [pt_j h]
      · rw [pt_k h, h0 _ h.2.2.symm]
    · intro c _
      exact pt_j h _ _ _
  rw [this, Nat.card_Ico]

/-- The partition of `T` by the pattern of zero coordinates. -/
theorem card_T : S.T.card = 1 + ∑ j, (S.ax j - 1) + ∑ k, (S.pl k).card + S.inn.card := by
  classical
  have key : ∀ u : V, (1 : ℕ) = (if u = 0 then 1 else 0)
      + ∑ j, (if 1 ≤ u j ∧ ∀ l, l ≠ j → u l = 0 then 1 else 0)
      + ∑ k, (if u k = 0 ∧ ∀ l, l ≠ k → 1 ≤ u l then 1 else 0)
      + (if ∀ l, 1 ≤ u l then 1 else 0) := by
    intro u
    have hu0 : u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨a, b, c⟩; funext l; fin_cases l <;> assumption
    have hd : (if u = 0 then 1 else 0) = if u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 then 1 else 0 :=
      if_congr hu0 rfl rfl
    rw [hd]
    have e : ∀ q : Fin 3 → Prop, (∀ l, q l) ↔ q 0 ∧ q 1 ∧ q 2 := fun q => by
      constructor
      · exact fun h => ⟨h 0, h 1, h 2⟩
      · rintro ⟨a, b, c⟩ l; fin_cases l <;> assumption
    simp only [Fin.sum_univ_three, e]
    rcases Nat.eq_zero_or_pos (u 0) with a | a <;> rcases Nat.eq_zero_or_pos (u 1) with b | b <;>
      rcases Nat.eq_zero_or_pos (u 2) with c | c <;>
      simp [a, b, c, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero.1]
  have h0 : ∑ u ∈ S.T, (if u = (0 : V) then 1 else 0) = 1 := by
    rw [sum_ite_eq' S.T (0 : V) (fun _ => 1), ite_eq_left S.zero]
  calc S.T.card = ∑ u ∈ S.T, 1 := card_eq_sum_ones _
    _ = ∑ u ∈ S.T, ((if u = (0 : V) then 1 else 0)
        + ∑ j, (if 1 ≤ u j ∧ ∀ l, l ≠ j → u l = 0 then 1 else 0)
        + ∑ k, (if u k = 0 ∧ ∀ l, l ≠ k → 1 ≤ u l then 1 else 0)
        + (if ∀ l, 1 ≤ u l then 1 else 0)) := sum_congr rfl fun u _ => key u
    _ = 1 + ∑ j, (S.ax j - 1) + ∑ k, (S.pl k).card + S.inn.card := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h0, sum_comm,
          sum_comm (s := S.T) (t := univ)]
        congr 1
        · congr 1
          · congr 1
            exact sum_congr rfl fun j _ => by rw [← S.card_axp j, axp, card_filter]
          · exact sum_congr rfl fun k _ => by rw [pl, card_filter]
        · rw [inn, card_filter]

/-- **Lemma 4** for one family. -/
theorem family_count (h : D3 i j k) :
    ∑ c ∈ Ico 1 (S.ax j), (1 + S.fr i j c) + (S.in1 k).card = (S.ax j - 1) + (S.pl k).card := by
  rw [S.card_in1 h, S.card_pl h, ← sum_add_distrib]
  have : ∀ c ∈ Ico 1 (S.ax j), 1 + S.fr i j c + (S.xi i j c - 1) = 1 + (S.n i j c - 1) := by
    intro c _
    have := S.xi_le_n h c
    unfold fr
    omega
  rw [sum_congr rfl this, sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

/-- **Lemma 4**: `2(m - 1) = 2I + 2 I₁ + ∑ (1 + f)`. -/
theorem lemma4 : 2 * S.T.card = 2 + 2 * S.inn.card + 2 * ∑ k, (S.in1 k).card
    + ∑ j, (∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 1) j c)
      + ∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 2) j c)) := by
  have hT := S.card_T
  have e : ∀ j : Fin 3, (∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 1) j c)
      + ∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 2) j c)) + ((S.in1 (j + 2)).card
      + (S.in1 (j + 1)).card) = 2 * (S.ax j - 1) + ((S.pl (j + 2)).card + (S.pl (j + 1)).card) := by
    intro j
    have h1 := S.family_count (d3a j)
    have h2 := S.family_count (d3b j)
    omega
  have hs := sum_congr (s₁ := (univ : Finset (Fin 3))) rfl fun j _ => e j
  rw [sum_add_distrib] at hs
  have a1 : ∑ j : Fin 3, ((S.in1 (j + 2)).card + (S.in1 (j + 1)).card)
      = 2 * ∑ k, (S.in1 k).card := by
    simp only [Fin.sum_univ_three]
    have : (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 2 = 1 ∧ (0 : Fin 3) + 1 = 1
      ∧ (1 : Fin 3) + 1 = 2 ∧ (2 : Fin 3) + 1 = 0 := by decide
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := this
    rw [b1, b2, b3, b4, b5, b6]
    omega
  have a2 : ∑ j : Fin 3, (2 * (S.ax j - 1) + ((S.pl (j + 2)).card + (S.pl (j + 1)).card))
      = 2 * ∑ j, (S.ax j - 1) + 2 * ∑ k, (S.pl k).card := by
    simp only [Fin.sum_univ_three]
    have : (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 2 = 1 ∧ (0 : Fin 3) + 1 = 1
      ∧ (1 : Fin 3) + 1 = 2 ∧ (2 : Fin 3) + 1 = 0 := by decide
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := this
    rw [b1, b2, b3, b4, b5, b6]
    omega
  rw [a1, a2] at hs
  omega

end Stair
end Wilf
