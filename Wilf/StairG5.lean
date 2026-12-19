module

public import Wilf.StairG4

/-!
# Theorem G: combined inequality, final step, the class with all `g_i ≥ 2`
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3}

/-- `4` if the last point of the axis is maximal, `6 h_i` otherwise. -/
def tp (S : Stair) (i : Fin 3) : ℤ := 4 * (S.tau i : ℤ) + 6 * ((S.ax i : ℤ) - S.ax i * S.tau i)

theorem tp_cases (hax : ∀ l, 2 ≤ S.ax l) (i : Fin 3) :
    (S.tau i = 1 ∧ S.tp i = 4) ∨ (S.tau i = 0 ∧ S.tp i = 6 * (S.ax i : ℤ) ∧ 12 ≤ S.tp i) := by
  have h1 := hax i
  unfold tp tau
  split
  · left; refine ⟨rfl, ?_⟩; push_cast; ring
  · right
    refine ⟨rfl, ?_, ?_⟩
    · push_cast; ring
    · push_cast; linarith

/-- The part of one plane: corners of type `g`, and the labels `g`. -/
noncomputable def Gk (S : Stair) (i j k : Fin 3) : ℤ :=
  S.L2 i j k + S.L2 j i k - (S.gam k : ℤ) * (6 * S.g k - 4)

/-- The total of the lines at (A) points that do not end in a maximal element. -/
noncomputable def NRs (S : Stair) (i j k : Fin 3) : ℤ :=
  S.NR i j k + S.NR j i k + S.NR i k j + S.NR k i j + S.NR j k i + S.NR k j i

/-- **Inequality (5).** -/
theorem five (hax : ∀ l, 2 ≤ S.ax l) (h : D3 i j k) :
    -6 + (S.tp i + S.Si i j k) + (S.tp j + S.Si j i k) + (S.tp k + S.Si k i j)
      + (10 * (S.inn.card : ℤ) - 2 * ((S.in1 i).card + (S.in1 j).card + (S.in1 k).card))
      + S.Gk i j k + S.Gk i k j + S.Gk j k i + S.NRs i j k ≤ 2 * S.yy := by
  have h1 := S.master hax
  rw [total h, sum3z h, sum3z h, sum3z h] at h1
  unfold tp Gk NRs
  linarith

theorem NRs_nonneg (h : D3 i j k) : 0 ≤ S.NRs i j k := by
  unfold NRs
  have := NR_nonneg (S := S) h
  have := NR_nonneg (S := S) h.ij
  have := NR_nonneg (S := S) h.jk
  have := NR_nonneg (S := S) h.rot
  have := NR_nonneg (S := S) h.rot'
  have := NR_nonneg (S := S) h.rot.ij
  linarith

theorem Gk_two (h : D3 i j k) (hg : 2 ≤ S.g k) :
    S.Gk i j k = - ((S.gam k : ℤ) * (6 * S.g k - 4)) := by
  unfold Gk
  rw [L2_pair h, L2_zero h hg, sum_empty]
  ring

theorem Gk_one (h : D3 i j k) (hg : S.g k = 1) :
    ∑ t ∈ (S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j)),
      (S.wl i j k (t j) + S.wl j i k (t i) - 2) ≤ S.Gk i j k := by
  unfold Gk
  rw [L2_pair h, sum_sub_distrib, sum_const, nsmul_eq_mul, hg]
  have := gam_le_L2 h hg
  have : (S.gam k : ℤ) ≤ ((S.C k).filter (fun t => S.W i k (t i) ∧ S.W j k (t j))).card := by
    exact_mod_cast this
  push_cast
  linarith

/-! ### The final step -/

theorem yy_eq : S.yy = 3 * (S.Qh : ℤ) + 6 * S.mx.card + 1 - 4 * S.T.card := by
  have := S.Qh_eq
  unfold yy
  omega

theorem fin_aux {m Q K J y Y : ℤ} (hm : m = Q + 2 + Y) (hy : y = 3 * Q + 6 * K + 1 - 4 * m)
    (hJ : (6 * K - 4 - y) * (6 * K - 4 - y) ≤ 12 * J - 24) : (m + 1) * Y + 2 ≤ J := by
  have e : 3 * Y = 6 * K - 4 - y - (m + 1) := by linarith
  have e2 : 3 * ((m + 1) * Y) = (m + 1) * (6 * K - 4 - y - (m + 1)) := by rw [← e]; ring
  have e3 := sq_nonneg (2 * (m + 1) - (6 * K - 4 - y))
  have e4 : 4 * ((m + 1) * (6 * K - 4 - y - (m + 1)))
      = (6 * K - 4 - y) * (6 * K - 4 - y) - (2 * (m + 1) - (6 * K - 4 - y)) ^ 2 := by ring
  linarith

/-- From `y` to the bound. -/
theorem final (hm13 : 13 ≤ S.T.card) (hy : 0 ≤ S.yy) {L : ℤ} (hL : L ≤ S.J)
    (h4 : 4 ≤ S.mx.card → 0 ≤ 6 * (S.mx.card : ℤ) - 4 - S.yy →
      (6 * (S.mx.card : ℤ) - 4 - S.yy) * (6 * (S.mx.card : ℤ) - 4 - S.yy)
      ≤ 12 * L - 24) (h5 : 2 ≤ S.mx.card → 2 ≤ L) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have e := S.yy_eq
  by_cases hY : S.T.card ≤ S.Qh + 2
  · refine finish0 hY ?_
    by_cases hk : 2 ≤ S.mx.card
    · left
      have := h5 hk
      omega
    · right
      omega
  · obtain ⟨Y, hmY⟩ : ∃ Y, S.T.card = S.Qh + 2 + Y := ⟨S.T.card - (S.Qh + 2), by omega⟩
    refine finish hmY ?_
    have hK : 4 ≤ S.mx.card := by omega
    have := fin_aux (m := S.T.card) (Q := S.Qh) (K := S.mx.card) (J := S.J) (y := S.yy) (Y := Y)
      (by omega) e ((h4 hK (by omega)).trans (by linarith))
    exact_mod_cast this

/-- All maximal elements have multiplicity at least 5 if all planes are non-trivial. -/
theorem Kv_five (hF : S.Full) {v : ℕ} (hv : v ≤ 5) : S.Kv v = S.mx.card := by
  unfold Kv
  rw [filter_true_of_mem]
  intro t ht
  refine hv.trans ?_
  have hT := (S.mem_mx.1 ht).1
  -- some coordinate is positive, and not only one coordinate equal to 1
  by_contra hlt
  have hmu := mu_eq (d3c 0) t
  have hsum : t 0 + t (0 + 1) + t (0 + 2) ≤ 1 := by omega
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, ∀ l, l ≠ a → t l = 0 := by
    by_cases h0 : t 0 = 0
    · by_cases h1 : t (0 + 1) = 0
      · exact ⟨0 + 2, fun l hl => by
          rcases (d3c 0).all l with rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact absurd rfl hl⟩
      · exact ⟨0 + 1, fun l hl => by
          rcases (d3c 0).all l with rfl | rfl | rfl
          · exact h0
          · exact absurd rfl hl
          · omega⟩
    · exact ⟨0, fun l hl => by
        rcases (d3c 0).all l with rfl | rfl | rfl
        · exact absurd rfl hl
        · omega
        · omega⟩
  have h := d3c a
  have ha1 : t a ≤ 1 := by
    have : t a ≤ ∑ l, t l := single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [sum3 (d3c 0)] at this
    omega
  have hle : t ≤ pt a (a + 1) 1 1 0 := (le3 h).2 ⟨by rw [pt_i h]; exact ha1,
    by rw [ha _ h.1.symm]; exact Nat.zero_le _, by rw [ha _ h.2.1.symm]; exact Nat.zero_le _⟩
  have := (S.mem_mx.1 ht).2 _ (hF a (a + 1) h.1) hle
  have := congrFun this (a + 1)
  rw [pt_j h, ha _ h.1.symm] at this
  omega

theorem two_C2_int (n : ℕ) : 2 * (C2 n : ℤ) = (n : ℤ) * n - n := by
  have := two_C2 n
  zify at this
  linarith

theorem J_ge_s (hF : S.Full) {s : ℕ} (hs : S.mx.card ≤ S.Kv 6 + s) :
    5 * C2 S.mx.card + C2 (S.mx.card - s) ≤ S.J := by
  rw [J_eq, Kv_five hF (by norm_num), Kv_five hF (by norm_num), Kv_five hF (by norm_num),
    Kv_five hF (by norm_num), Kv_five hF (by norm_num)]
  have := C2_mono (show S.mx.card - s ≤ S.Kv 6 by omega)
  omega

/-- The final step: `s` is the number of maximal elements of multiplicity 5. -/
theorem final_s (hF : S.Full) (hm13 : 13 ≤ S.T.card) {s : ℕ} (hs : S.mx.card ≤ S.Kv 6 + s)
    (hs2 : s ≤ 2) (hy : (s : ℤ) ≤ S.yy) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have hJ := J_ge_s hF hs
  refine final (L := ((5 * C2 S.mx.card + C2 (S.mx.card - s) : ℕ) : ℤ)) hm13
    (by have : (0 : ℤ) ≤ s := Int.natCast_nonneg s
        linarith) (by exact_mod_cast hJ) ?_ ?_
  · intro hK hB
    have e1 := two_C2_int S.mx.card
    have e2 := two_C2_int (S.mx.card - s)
    have e3 : ((S.mx.card - s : ℕ) : ℤ) = S.mx.card - s := by omega
    rw [e3] at e2
    have hK' : (4 : ℤ) ≤ S.mx.card := by exact_mod_cast hK
    have hB2 : (6 * (S.mx.card : ℤ) - 4 - S.yy) * (6 * (S.mx.card : ℤ) - 4 - S.yy)
        ≤ (6 * (S.mx.card : ℤ) - 4 - s) * (6 * (S.mx.card : ℤ) - 4 - s) :=
      mul_le_mul (by linarith) (by linarith) hB (by linarith)
    refine hB2.trans ?_
    push_cast
    have e4 : 12 * (5 * (C2 S.mx.card : ℤ) + C2 (S.mx.card - s)) - 24
        = 30 * ((S.mx.card : ℤ) * S.mx.card - S.mx.card)
          + 6 * (((S.mx.card : ℤ) - s) * (S.mx.card - s) - (S.mx.card - s)) - 24 := by
      linarith
    rw [e4]
    have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs3 with rfl | rfl | rfl <;> push_cast <;> nlinarith
  · intro hK
    have : C2 2 ≤ C2 S.mx.card := C2_mono hK
    have e : C2 2 = 1 := by decide
    have : 2 ≤ 5 * C2 S.mx.card + C2 (S.mx.card - s) := by omega
    exact_mod_cast this

end Wilf.Stair
