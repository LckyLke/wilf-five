module

public import Mathlib

/-!
# Staircases in `ℕ³`: lines, heights, maximal elements

A staircase is a finite divisor-closed `T ⊆ ℕ³` with at most one minimal non-member of full
support. The case without such an element is covered by a `g` with very large coordinates.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace Wilf

/-- Exponent vectors in three variables. -/
abbrev V := Fin 3 → ℕ

/-- `i, j, k` are the three coordinates in some order. -/
def D3 (i j k : Fin 3) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

instance (i j k : Fin 3) : Decidable (D3 i j k) := by unfold D3; infer_instance

theorem D3.all {i j k : Fin 3} (h : D3 i j k) (x : Fin 3) : x = i ∨ x = j ∨ x = k := by
  unfold D3 at h; revert i j k x; decide

theorem D3.ij {i j k : Fin 3} (h : D3 i j k) : D3 j i k := ⟨h.1.symm, h.2.2, h.2.1⟩
theorem D3.jk {i j k : Fin 3} (h : D3 i j k) : D3 i k j := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem D3.rot {i j k : Fin 3} (h : D3 i j k) : D3 j k i := h.ij.jk
theorem D3.rot' {i j k : Fin 3} (h : D3 i j k) : D3 k i j := h.rot.rot

/-- The vector with coordinates `x` at `i`, `y` at `j`, and `z` elsewhere. -/
def pt (i j : Fin 3) (x y z : ℕ) : V := fun l => if l = i then x else if l = j then y else z

section Pt
variable {i j k : Fin 3} (h : D3 i j k) (x y z : ℕ)
include h

@[simp] theorem pt_i : pt i j x y z i = x := by simp [pt]
@[simp] theorem pt_j : pt i j x y z j = y := by simp [pt, h.1.symm]
@[simp] theorem pt_k : pt i j x y z k = z := by simp [pt, h.2.1.symm, h.2.2.symm]

theorem ext3 {u v : V} (hi : u i = v i) (hj : u j = v j) (hk : u k = v k) : u = v := by
  funext l
  rcases h.all l with rfl | rfl | rfl <;> assumption

theorem eq_pt (u : V) : u = pt i j (u i) (u j) (u k) :=
  ext3 h (pt_i h _ _ _).symm (pt_j h _ _ _).symm (pt_k h _ _ _).symm

theorem le3 {u v : V} : u ≤ v ↔ u i ≤ v i ∧ u j ≤ v j ∧ u k ≤ v k := by
  constructor
  · exact fun hle => ⟨hle i, hle j, hle k⟩
  · rintro ⟨h1, h2, h3⟩ l
    rcases h.all l with rfl | rfl | rfl <;> assumption

theorem pt_le {x' y' z' : ℕ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    pt i j x y z ≤ pt i j x' y' z' := by
  rw [le3 h, pt_i h, pt_i h, pt_j h, pt_j h, pt_k h, pt_k h]
  exact ⟨hx, hy, hz⟩

theorem update_i (x' : ℕ) : Function.update (pt i j x y z) i x' = pt i j x' y z := by
  apply ext3 h
  · rw [Function.update_self, pt_i h]
  · rw [Function.update_of_ne h.1.symm, pt_j h, pt_j h]
  · rw [Function.update_of_ne h.2.1.symm, pt_k h, pt_k h]

theorem update_j (y' : ℕ) : Function.update (pt i j x y z) j y' = pt i j x y' z := by
  apply ext3 h
  · rw [Function.update_of_ne h.1, pt_i h, pt_i h]
  · rw [Function.update_self, pt_j h]
  · rw [Function.update_of_ne h.2.2.symm, pt_k h, pt_k h]

theorem update_k (z' : ℕ) : Function.update (pt i j x y z) k z' = pt i j x y z' := by
  apply ext3 h
  · rw [Function.update_of_ne h.2.1, pt_i h, pt_i h]
  · rw [Function.update_of_ne h.2.2, pt_j h, pt_j h]
  · rw [Function.update_self, pt_k h]

theorem pt_ij : pt i j x y z = pt j i y x z := by
  apply ext3 h
  · rw [pt_i h, pt_j h.ij]
  · rw [pt_j h, pt_i h.ij]
  · rw [pt_k h, pt_k h.ij]

theorem pt_jk : pt i j x y z = pt i k x z y := by
  apply ext3 h
  · rw [pt_i h, pt_i h.jk]
  · rw [pt_j h, pt_k h.jk]
  · rw [pt_k h, pt_j h.jk]

theorem sum3 (u : V) : ∑ l, u l = u i + u j + u k := by
  have : (univ : Finset (Fin 3)) = {i, j, k} := by
    ext l; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact h.all l
  rw [this, sum_insert (by simp [h.1, h.2.1]), sum_insert (by simp [h.2.2]), sum_singleton,
    add_assoc]

end Pt

/-- A staircase. -/
structure Stair where
  T : Finset V
  zero : (0 : V) ∈ T
  down : ∀ {u v : V}, u ∈ T → v ≤ u → v ∈ T
  g : V
  gpos : ∀ i, 1 ≤ g i
  gnot : g ∉ T
  star : ∀ u : V, (∀ i, Function.update u i 0 ∈ T) → ¬ g ≤ u → u ∈ T

namespace Stair

variable (S : Stair)

/-- A strict bound for all coordinates. -/
def bd : ℕ := S.T.sup (fun u => ∑ i, u i) + 1

theorem lt_bd {u : V} (hu : u ∈ S.T) (i : Fin 3) : u i < S.bd := by
  have h1 : ∑ l, u l ≤ S.T.sup fun u => ∑ l, u l := le_sup (f := fun u : V => ∑ l, u l) hu
  have h2 : u i ≤ ∑ l, u l := single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold bd; omega

variable {i j k : Fin 3}

/-- Membership in coordinates. -/
theorem mem_iff (h : D3 i j k) (x y z : ℕ) : pt i j x y z ∈ S.T ↔
    pt i j x y 0 ∈ S.T ∧ pt i j x 0 z ∈ S.T ∧ pt i j 0 y z ∈ S.T
      ∧ ¬ (S.g i ≤ x ∧ S.g j ≤ y ∧ S.g k ≤ z) := by
  constructor
  · intro hu
    refine ⟨S.down hu (pt_le h _ _ _ le_rfl le_rfl (Nat.zero_le _)),
      S.down hu (pt_le h _ _ _ le_rfl (Nat.zero_le _) le_rfl),
      S.down hu (pt_le h _ _ _ (Nat.zero_le _) le_rfl le_rfl), fun hg => S.gnot (S.down hu ?_)⟩
    rw [le3 h, pt_i h, pt_j h, pt_k h]
    exact hg
  · rintro ⟨h1, h2, h3, h4⟩
    refine S.star _ (fun l => ?_) fun hg => h4 ?_
    · rcases h.all l with rfl | rfl | rfl
      · rw [update_i h]; exact h3
      · rw [update_j h]; exact h2
      · rw [update_k h]; exact h1
    · rw [le3 h, pt_i h, pt_j h, pt_k h] at hg
      exact hg

theorem mono (h : D3 i j k) {x y z x' y' z' : ℕ} (hu : pt i j x' y' z' ∈ S.T) (hx : x ≤ x')
    (hy : y ≤ y') (hz : z ≤ z') : pt i j x y z ∈ S.T :=
  S.down hu (pt_le h _ _ _ hx hy hz)

/-- The number of points of `T` on the line `{(·, y, z)}` in direction `i`. -/
def ln (i j : Fin 3) (y z : ℕ) : ℕ := ((range S.bd).filter fun x => pt i j x y z ∈ S.T).card

theorem lt_ln (h : D3 i j k) {x y z : ℕ} : x < S.ln i j y z ↔ pt i j x y z ∈ S.T := by
  have key : ((range S.bd).filter fun x => pt i j x y z ∈ S.T) = range (S.ln i j y z) := by
    have hsub : ∀ n, ∀ s : Finset ℕ, (∀ a ∈ s, ∀ b, b ≤ a → b ∈ s) → s.card = n → s = range n := by
      intro n s hs hn
      have h1 : s ⊆ range n := by
        intro a ha
        have : range (a + 1) ⊆ s := fun b hb => hs a ha b (by
          have := mem_range.1 hb; omega)
        have := card_le_card this
        rw [card_range, hn] at this
        exact mem_range.2 (by omega)
      exact eq_of_subset_of_card_le h1 (by rw [card_range, hn])
    refine hsub _ _ ?_ rfl
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    refine mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 ha1; omega), ?_⟩
    exact S.mono h ha2 hb le_rfl le_rfl
  constructor
  · intro hx
    have : x ∈ (range S.bd).filter fun x => pt i j x y z ∈ S.T := by
      rw [key]; exact mem_range.2 hx
    exact (mem_filter.1 this).2
  · intro hx
    have hb := S.lt_bd hx i
    rw [pt_i h] at hb
    have : x ∈ (range S.bd).filter fun x => pt i j x y z ∈ S.T :=
      mem_filter.2 ⟨mem_range.2 hb, hx⟩
    rw [key] at this
    exact mem_range.1 this

theorem ln_anti (h : D3 i j k) {y z y' z' : ℕ} (hy : y ≤ y') (hz : z ≤ z') :
    S.ln i j y' z' ≤ S.ln i j y z := by
  by_contra hlt
  have : S.ln i j y z < S.ln i j y' z' := by omega
  rw [S.lt_ln h] at this
  exact absurd ((S.lt_ln h).2 (S.mono h this le_rfl hy hz)) (lt_irrefl _)

theorem ln_swap (h : D3 i j k) (y z : ℕ) : S.ln i j y z = S.ln i k z y := by
  apply Nat.le_antisymm
  · by_contra hlt
    have h1 : S.ln i k z y < S.ln i j y z := by omega
    rw [S.lt_ln h, pt_jk h] at h1
    exact absurd ((S.lt_ln h.jk).2 h1) (lt_irrefl _)
  · by_contra hlt
    have h1 : S.ln i j y z < S.ln i k z y := by omega
    rw [S.lt_ln h.jk, ← pt_jk h] at h1
    exact absurd ((S.lt_ln h).2 h1) (lt_irrefl _)

/-- The height: the longest way up from `u` inside `T`. -/
def ht (u : V) : ℕ := (S.T.filter fun v => u ≤ v).sup fun v => ∑ l, (v l - u l)

theorem le_ht {u v : V} (hv : v ∈ S.T) (huv : u ≤ v) : ∑ l, (v l - u l) ≤ S.ht u :=
  le_sup (f := fun v : V => ∑ l, (v l - u l)) (mem_filter.2 ⟨hv, huv⟩)

theorem exists_ht {u : V} (hu : u ∈ S.T) : ∃ v ∈ S.T, u ≤ v ∧ ∑ l, (v l - u l) = S.ht u := by
  obtain ⟨v, hv, hvs⟩ := exists_mem_eq_sup (S.T.filter fun v => u ≤ v)
    ⟨u, mem_filter.2 ⟨hu, le_refl u⟩⟩ fun v => ∑ l, (v l - u l)
  exact ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2, hvs.symm⟩

/-- The maximal elements. -/
def mx : Finset V := S.T.filter fun t => ∀ v ∈ S.T, t ≤ v → v = t

theorem mem_mx {t : V} : t ∈ S.mx ↔ t ∈ S.T ∧ ∀ v ∈ S.T, t ≤ v → v = t := by simp [mx]

theorem ht_pos_of_not_mx {u : V} (hu : u ∈ S.T) (hn : u ∉ S.mx) : 1 ≤ S.ht u := by
  rw [mem_mx] at hn
  push Not at hn
  obtain ⟨v, hv, huv, hne⟩ := hn hu
  refine le_trans ?_ (S.le_ht hv huv)
  by_contra hlt
  apply hne
  have h0 : ∑ l, (v l - u l) = 0 := by omega
  funext l
  have h1 : v l - u l = 0 := (sum_eq_zero_iff.1 h0) l (mem_univ l)
  have h2 : u l ≤ v l := huv l
  omega

theorem ht_eq_zero_of_mx {u : V} (hu : u ∈ S.mx) : S.ht u = 0 := by
  obtain ⟨h1, h2⟩ := S.mem_mx.1 hu
  obtain ⟨v, hv, huv, hvs⟩ := S.exists_ht h1
  have := h2 v hv huv
  subst this
  rw [← hvs]
  exact sum_eq_zero fun l _ => by omega

/-- Maximality in coordinates. -/
theorem mx_iff (h : D3 i j k) {x y z : ℕ} : pt i j x y z ∈ S.mx ↔
    S.ln i j y z = x + 1 ∧ S.ln j i x z = y + 1 ∧ S.ln k i x y = z + 1 := by
  have e1 : ∀ a, pt j i a x z = pt i j x a z := fun a => (pt_ij h x a z).symm
  have e2 : ∀ a, pt k i a x y = pt i j x y a := fun a => by
    rw [pt_jk h, pt_ij h.jk]
  constructor
  · intro ht
    obtain ⟨h1, h2⟩ := S.mem_mx.1 ht
    refine ⟨?_, ?_, ?_⟩
    · have a1 : x < S.ln i j y z := (S.lt_ln h).2 h1
      by_contra hne
      have a2 : pt i j (x + 1) y z ∈ S.T := (S.lt_ln h).1 (by omega)
      have := h2 _ a2 (pt_le h _ _ _ (Nat.le_succ x) le_rfl le_rfl)
      have := congrFun this i
      rw [pt_i h, pt_i h] at this
      omega
    · have a1 : y < S.ln j i x z := (S.lt_ln h.ij).2 (by rw [e1]; exact h1)
      by_contra hne
      have a2 : pt j i (y + 1) x z ∈ S.T := (S.lt_ln h.ij).1 (by omega)
      rw [e1] at a2
      have := h2 _ a2 (pt_le h _ _ _ le_rfl (Nat.le_succ y) le_rfl)
      have := congrFun this j
      rw [pt_j h, pt_j h] at this
      omega
    · have a1 : z < S.ln k i x y := (S.lt_ln h.rot').2 (by rw [e2]; exact h1)
      by_contra hne
      have a2 : pt k i (z + 1) x y ∈ S.T := (S.lt_ln h.rot').1 (by omega)
      rw [e2] at a2
      have := h2 _ a2 (pt_le h _ _ _ le_rfl le_rfl (Nat.le_succ z))
      have := congrFun this k
      rw [pt_k h, pt_k h] at this
      omega
  · rintro ⟨h1, h2, h3⟩
    refine S.mem_mx.2 ⟨(S.lt_ln h).1 (by omega), fun v hv hle => ?_⟩
    rw [eq_pt h v] at hv hle ⊢
    rw [le3 h, pt_i h, pt_i h, pt_j h, pt_j h, pt_k h, pt_k h] at hle
    obtain ⟨b1, b2, b3⟩ := hle
    have c1 : v i < S.ln i j y z := (S.lt_ln h).2 (S.mono h hv le_rfl b2 b3)
    have c2 : v j < S.ln j i x z := (S.lt_ln h.ij).2 (by rw [e1]; exact S.mono h hv b1 le_rfl b3)
    have c3 : v k < S.ln k i x y := (S.lt_ln h.rot').2 (by rw [e2]; exact S.mono h hv b1 b2 le_rfl)
    have d1 : v i = x := by omega
    have d2 : v j = y := by omega
    have d3 : v k = z := by omega
    rw [d1, d2, d3]

end Stair
end Wilf
