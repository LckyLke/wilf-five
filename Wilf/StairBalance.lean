module

public import Wilf.StairPay

/-!
# The balance of the axis points
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable (S : Stair) {i j k : Fin 3}

/-- The end of the line is maximal. -/
def Tp (i j : Fin 3) (c : ℕ) : Prop := S.en i j c ∈ S.mx

/-- (6b) Lines with a maximal end in one family have different lengths. -/
theorem n_lt_of_Tp (h : D3 i j k) {c c' : ℕ} (ht : S.Tp i j c) (hn : 1 ≤ S.n i j c)
    (hcc : c < c') : S.n i j c' < S.n i j c := by
  by_contra hlt
  have h1 : pt i j (S.n i j c - 1) c' 0 ∈ S.T := (S.lt_ln h).1 (by unfold n at hn hlt ⊢; omega)
  obtain ⟨-, h2⟩ := S.mem_mx.1 ht
  have := h2 _ h1 (pt_le h _ _ _ le_rfl hcc.le le_rfl)
  have := congrFun this j
  rw [pt_j h] at this
  unfold en at this
  rw [pt_j h] at this
  omega

/-- The point `c e_j`, stepped in direction `k`, is in `T` iff the companion line is long. -/
theorem step_iff (h : D3 i j k) (c : ℕ) : pt i j 0 c 1 ∈ S.T ↔ 2 ≤ S.n k j c := by
  have e : ∀ z, pt k j z c 0 = pt i j 0 c z := fun z => by
    apply ext3 h
    · simp [pt, h.1, h.2.1]
    · simp [pt, h.1.symm, h.2.2]
    · simp [pt, h.2.1.symm, h.2.2.symm]
  have : 2 ≤ S.n k j c ↔ 1 < S.n k j c := Iff.rfl
  rw [this]
  unfold n
  rw [S.lt_ln h.rot.ij, e]

theorem xi_pos_iff (h : D3 i j k) (c : ℕ) : 1 ≤ S.xi i j c ↔ 2 ≤ S.n k j c := by
  rw [← S.step_iff h]
  have : 1 ≤ S.xi i j c ↔ 0 < S.xi i j c := Iff.rfl
  rw [this]
  unfold xi
  rw [S.lt_ln h]

/-- On a line with a maximal end, the step in the third direction stops before the end. -/
theorem xi_lt_of_Tp (h : D3 i j k) {c : ℕ} (hn : 1 ≤ S.n i j c) (ht : S.Tp i j c) :
    S.xi i j c < S.n i j c := by
  by_contra hlt
  have h1 : pt i j (S.n i j c - 1) c 1 ∈ S.T := (S.lt_ln h).1 (by unfold xi at hlt; omega)
  obtain ⟨-, h2⟩ := S.mem_mx.1 ht
  have := h2 _ h1 (pt_le h _ _ _ le_rfl le_rfl (Nat.zero_le _))
  have := congrFun this k
  rw [pt_k h] at this
  unfold en at this
  rw [pt_k h] at this
  omega

variable {S} {R : Fin 3 → Fin 3 → ℕ → Prop}

/-- `c e_j` seen from the line in direction `i`, if that line is short. -/
theorem en_short (_h : D3 i j k) {c : ℕ} (hn : S.n i j c = 1) : S.en i j c = pt i j 0 c 0 := by
  unfold en; rw [hn]

theorem pt_companion (h : D3 i j k) (c : ℕ) : pt k j 0 c 0 = pt i j 0 c 0 := by
  apply ext3 h
  · simp [pt, h.1, h.2.1]
  · simp [pt, h.1.symm, h.2.2]
  · simp [pt, h.2.1.symm, h.2.2.symm]

/-- The height of `c e_j` is at least the length of its lines minus one. -/
theorem h1_axis (h : D3 i j k) {c : ℕ} (hn : 1 ≤ S.n i j c) :
    S.n i j c - 2 ≤ S.h1 (pt i j 0 c 0) := by
  have hend : pt i j (S.n i j c - 1) c 0 ∈ S.T := (S.lt_ln h).1 (by unfold n at hn ⊢; omega)
  have := S.le_ht hend (pt_le h 0 c 0 (Nat.zero_le (S.n i j c - 1)) le_rfl le_rfl)
  rw [sum3 h, pt_i h, pt_i h, pt_j h, pt_j h, pt_k h, pt_k h] at this
  unfold h1
  omega

/-- If the line in direction `i` through `c e_j` is long, then `c e_j` is not maximal. -/
theorem not_mx_of_long (h : D3 i j k) {c : ℕ} (hn : 2 ≤ S.n i j c) : pt i j 0 c 0 ∉ S.mx := by
  intro hm
  obtain ⟨-, h2⟩ := S.mem_mx.1 hm
  have h1 : pt i j 1 c 0 ∈ S.T := (S.lt_ln h).1 (by unfold n at hn; omega)
  have := congrFun (h2 _ h1 (pt_le h _ _ _ (Nat.zero_le _) le_rfl le_rfl)) i
  rw [pt_i h, pt_i h] at this
  omega

/-- If `c e_j` is maximal then it is the last point of its axis. -/
theorem last_of_mx (h : D3 i j k) {c : ℕ} (hm : pt i j 0 c 0 ∈ S.mx) : c + 1 = S.ax j := by
  obtain ⟨h1, h2⟩ := S.mem_mx.1 hm
  have a1 : c < S.ax j := (S.lt_ax h).2 h1
  by_contra hne
  have a2 : pt i j 0 (c + 1) 0 ∈ S.T := (S.lt_ax h).1 (by omega)
  have := congrFun (h2 _ a2 (pt_le h _ _ _ le_rfl (Nat.le_succ c) le_rfl)) j
  rw [pt_j h, pt_j h] at this
  omega

/-- The classes of (A) lines: `xi` is constant on each class. -/
theorem xi_class (h : D3 i j k) {c : ℕ} (hn' : 2 ≤ S.n k j c)
    (hlt : S.xi i j c < S.n i j c) :
    S.xi i j c = if S.g k = 1 ∧ S.g j ≤ c then min (S.ln i j 0 1) (S.g i) else S.ln i j 0 1 := by
  have hstep := (S.step_iff h c).2 hn'
  -- membership on the shifted line
  have key : ∀ x, x < S.n i j c → (x < S.xi i j c ↔ x < S.ln i j 0 1
      ∧ ¬ (S.g i ≤ x ∧ S.g j ≤ c ∧ S.g k ≤ 1)) := by
    intro x hx
    unfold xi
    rw [S.lt_ln h, S.mem_iff h, S.lt_ln h]
    unfold n at hx
    rw [S.lt_ln h] at hx
    constructor
    · rintro ⟨-, a, -, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨hx, a, hstep, b⟩
  have hgk := S.gpos k
  have h0 := key _ hlt
  have hself : ¬ S.xi i j c < S.xi i j c := lt_irrefl _
  by_cases hcl : S.g k = 1 ∧ S.g j ≤ c
  · rw [ite_eq_left hcl]
    have hx1 : S.ln i j 0 1 ≤ S.xi i j c ∨ S.g i ≤ S.xi i j c := by
      by_contra hcon
      push Not at hcon
      exact hself (h0.2 ⟨hcon.1, fun hh => by omega⟩)
    have hx2 : S.xi i j c ≤ S.ln i j 0 1 ∧ S.xi i j c ≤ S.g i := by
      rcases Nat.eq_zero_or_pos (S.xi i j c) with hz | hz
      · omega
      · have := (key (S.xi i j c - 1) (by omega)).1 (by omega)
        refine ⟨by omega, ?_⟩
        by_contra hcon
        exact this.2 ⟨by omega, hcl.2, by omega⟩
    omega
  · rw [ite_eq_right hcl]
    have hx1 : S.ln i j 0 1 ≤ S.xi i j c := by
      by_contra hcon
      exact hself (h0.2 ⟨by omega, fun hh => hcl ⟨by omega, hh.2.1⟩⟩)
    have hx2 : S.xi i j c ≤ S.ln i j 0 1 := by
      rcases Nat.eq_zero_or_pos (S.xi i j c) with hz | hz
      · omega
      · have := (key (S.xi i j c - 1) (by omega)).1 (by omega)
        omega
    omega

end Wilf.Stair

namespace Wilf.Stair

variable (S : Stair) {R : Fin 3 → Fin 3 → ℕ → Prop} {i j k : Fin 3}

/-- An (A) line with a maximal end. -/
def ArC (i j k : Fin 3) (c : ℕ) : Prop := S.Tp i j c ∧ 2 ≤ S.n i j c ∧ 2 ≤ S.n k j c

/-- Class beta. -/
def Be (j k : Fin 3) (c : ℕ) : Prop := S.g k = 1 ∧ S.g j ≤ c

variable {S}

end Wilf.Stair

namespace Wilf.Stair

variable (S : Stair) (R : Fin 3 → Fin 3 → ℕ → Prop)

/-- The sum of `t_i + 1` over the maximal elements and all directions. -/
def EM : ℕ := ∑ t ∈ S.mx, ∑ i, (t i + 1)

end Wilf.Stair
