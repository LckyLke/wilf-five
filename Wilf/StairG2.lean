module

public import Wilf.StairG1

/-!
# Theorem G: the weights of lines and of axis points
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable {S : Stair} {i j k : Fin 3}

/-- `3 C2(f-1) - f`. -/
def psi3 (f : ℕ) : ℤ := 3 * (C2 (f - 1) : ℤ) - f

theorem psi3_vals : psi3 0 = 0 ∧ psi3 1 = -1 ∧ psi3 2 = -2 := by
  unfold psi3 C2; decide

theorem psi3_big {f : ℕ} (hf : 3 ≤ f) : 0 ≤ psi3 f := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hf
  have e : 3 + r - 1 = r + 2 := by omega
  have h1 : C2 (r + 2) = C2 (r + 1) + (r + 1) := C2_succ (r + 1)
  unfold psi3
  rw [e]
  omega

theorem psi3_ge (f : ℕ) : -2 ≤ psi3 f := by
  rcases Nat.lt_or_ge f 3 with h | h
  · obtain ⟨a, b, c⟩ := psi3_vals
    interval_cases f <;> omega
  · have := psi3_big h; omega

/-- Equality with the value -2 only for `f = 2`. -/
theorem psi3_ge' {f : ℕ} (hf : f ≠ 2) : -1 ≤ psi3 f := by
  rcases Nat.lt_or_ge f 3 with h | h
  · obtain ⟨a, b, c⟩ := psi3_vals
    interval_cases f <;> omega
  · have := psi3_big h; omega

/-- Value of a (B) point whose long line has length `n` and a maximal end. -/
def bB (n : ℕ) : ℤ := psi3 (n - 1) + 6 * ((n : ℤ) - 2)

theorem bB_two : bB 2 = -1 := by
  unfold bB; rw [show 2 - 1 = 1 from rfl, psi3_vals.2.1]; norm_num

theorem bB_big {n : ℕ} (hn : 3 ≤ n) : 4 ≤ bB n := by
  have := psi3_ge (n - 1)
  unfold bB
  omega

theorem wl_N (h : D3 i j k) {c : ℕ} (hc : c < S.ax j) (hR : ¬ S.Real i j c) :
    5 * (S.n i j c : ℤ) - 3 ≤ S.wl i j k c := by
  classical
  have hn := S.n_pos h hc
  have h1 : 2 * S.n i j c ≤ S.pay S.Real i j k c := by
    unfold pay
    rw [ite_eq_right hR]
    omega
  have h2 : S.fr i j c ≤ S.n i j c - 1 := by unfold fr; omega
  unfold wl
  rw [ite_eq_right hR]
  omega

/-- Lines that are not realized, with `xi = 2`. -/
theorem wl_N2 (h : D3 i j k) {c : ℕ} (hR : ¬ S.Real i j c)
    (hx : 2 ≤ S.xi i j c) : 8 ≤ S.wl i j k c := by
  classical
  have h1 : 2 * S.n i j c ≤ S.pay S.Real i j k c := by
    unfold pay
    rw [ite_eq_right hR]
    omega
  have h3 := S.xi_le_n h c
  have h2 : S.fr i j c + 2 ≤ S.n i j c := by unfold fr; omega
  unfold wl
  rw [ite_eq_right hR]
  omega

theorem wl_shortN (_h : D3 i j k) {c : ℕ} (hn : S.n i j c = 1) (hR : ¬ S.Real i j c) :
    2 + 6 * (S.h1 (S.en i j c) : ℤ) ≤ S.wl i j k c := by
  classical
  have h1 : 2 + 2 * S.h1 (S.en i j c) ≤ S.pay S.Real i j k c := by
    unfold pay
    rw [ite_eq_right hR, hn]
    omega
  have h2 : S.fr i j c = 0 := by unfold fr; omega
  unfold wl
  rw [ite_eq_right hR, h2]
  omega

theorem wl_R2 (_h : D3 i j k) {c : ℕ} (hn : S.n i j c = 1) (hR : S.Real i j c) :
    6 * (S.h1 (S.en i j c) : ℤ) ≤ S.wl i j k c := by
  classical
  have h1 : 2 * S.h1 (S.en i j c) ≤ S.pay S.Real i j k c := by
    unfold pay; rw [hn]; omega
  have h2 : S.fr i j c = 0 := by unfold fr; omega
  unfold wl
  rw [ite_eq_left hR, h2]
  omega

theorem wl_R3 (h : D3 i j k) {c : ℕ} (hR : S.Real i j c) (ht : ¬ S.Tp i j c)  :
    0 ≤ S.wl i j k c := by
  classical
  have h2 := S.xi_eq_of_real h hR ht
  have h3 : S.fr i j c = 0 := by unfold fr; omega
  unfold wl
  rw [ite_eq_left hR, h3]
  omega

theorem wl_Tp (h : D3 i j k) {c : ℕ} (h1 : 1 ≤ c) (hc : c < S.ax j) (ht : S.Tp i j c) :
    psi3 (S.fr i j c) ≤ S.wl i j k c := by
  classical
  have hn := S.n_pos h hc
  have hR := S.real_of_R1 h h1 hc ht
  have h2 := S.om_ge h c
  have h3 : S.om i j k c ≤ S.pay S.Real i j k c := by unfold pay; omega
  have hx := S.xi_lt_of_Tp h hn ht
  have e : S.n i j c - 1 - max 1 (S.xi i j c) = S.fr i j c - 1 := by
    unfold fr
    rcases Nat.lt_or_ge (S.xi i j c) 1 with hh | hh
    · rw [max_eq_left hh.le]; omega
    · rw [max_eq_right hh]; omega
  rw [e] at h2
  unfold wl psi3
  rw [ite_eq_left hR]
  omega

/-- A short line whose end is not maximal, next to a long line. -/
theorem wl_short (h : D3 i j k) {c : ℕ} (hn : S.n i j c = 1) :
    6 * (S.h1 (S.en i j c) : ℤ) ≤ S.wl i j k c := by
  by_cases hR : S.Real i j c
  · exact wl_R2 h hn hR
  · have := wl_shortN h hn hR; omega

/-- (C) Both lines at `c e_j` are short. -/
theorem wpoint_C (h : D3 i j k) {c : ℕ} (hn : S.n i j c = 1)
    (hn' : S.n k j c = 1) : 0 ≤ S.wl i j k c + S.wl k j i c := by
  have a := wl_short h hn
  have b := wl_short h.rot.ij hn'
  have : (0 : ℤ) ≤ (S.h1 (S.en i j c) : ℤ) := by positivity
  have : (0 : ℤ) ≤ (S.h1 (S.en k j c) : ℤ) := by positivity
  linarith

/-- (B) Exactly the line in direction `i` is long, with a maximal end. -/
theorem wpoint_B (h : D3 i j k) {c : ℕ} (h1 : 1 ≤ c) (hc : c < S.ax j)
    (hn : 2 ≤ S.n i j c) (hn' : S.n k j c = 1) (hT : S.Tp i j c) :
    bB (S.n i j c) ≤ S.wl i j k c + S.wl k j i c := by
  have hxi : S.xi i j c = 0 := by
    have : ¬ 1 ≤ S.xi i j c := fun hh => by
      have := (S.xi_pos_iff h c).1 hh
      omega
    omega
  have e2 : S.en k j c = pt i j 0 c 0 := by rw [en_short h.rot.ij hn', pt_companion h]
  have a1 := wl_Tp h h1 hc hT
  have hh := h1_axis h (by omega : 1 ≤ S.n i j c)
  rw [← e2] at hh
  have a2 := wl_short h.rot.ij hn'
  have hfr : S.fr i j c = S.n i j c - 1 := by unfold fr; omega
  rw [hfr] at a1
  unfold bB
  omega

/-- (B) Exactly the line in direction `i` is long, its end is not maximal. -/
theorem wpoint_B' (h : D3 i j k) {c : ℕ} (hc : c < S.ax j)
    (hn : 2 ≤ S.n i j c) (hn' : S.n k j c = 1) (hT : ¬ S.Tp i j c) :
    9 ≤ S.wl i j k c + S.wl k j i c := by
  have hxi : S.xi i j c = 0 := by
    have : ¬ 1 ≤ S.xi i j c := fun hh => by
      have := (S.xi_pos_iff h c).1 hh
      omega
    omega
  have e2 : S.en k j c = pt i j 0 c 0 := by rw [en_short h.rot.ij hn', pt_companion h]
  have t2 : ¬ S.Tp k j c := by unfold Tp; rw [e2]; exact not_mx_of_long h hn
  have n1 : ¬ S.Real i j c := fun hR => by
    have := S.xi_eq_of_real h hR hT
    omega
  have n2 : ¬ S.Real k j c := fun hR => hT (S.R1_of_len_one h.rot.ij hR t2 hn').1
  have a1 := wl_N h hc n1
  have a2 := wl_N h.rot.ij hc n2
  omega

/-- (A) A line that does not end in a maximal element. -/
theorem wline_A (h : D3 i j k) {c : ℕ} (hc : c < S.ax j) (hT : ¬ S.Tp i j c) :
    0 ≤ S.wl i j k c := by
  by_cases hR : S.Real i j c
  · exact wl_R3 h hR hT
  · have := wl_N h hc hR
    have := S.n_pos h hc
    omega

end Wilf.Stair
