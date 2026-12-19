module

public import Mathlib

/-!
# Numerical semigroups and the statement of Wilf's conjecture
-/

@[expose] public section

open Finset

namespace Wilf

/-- A numerical semigroup: a submonoid of `ℕ` with finite complement. -/
structure NumSgp where
  carrier : AddSubmonoid ℕ
  cofinite : ((carrier : Set ℕ)ᶜ).Finite

instance : Membership ℕ NumSgp := ⟨fun S n => n ∈ S.carrier⟩

namespace NumSgp

variable (S : NumSgp)

theorem zero_mem : 0 ∈ S := S.carrier.zero_mem
variable {S} in
theorem add_mem {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S := S.carrier.add_mem ha hb

theorem exists_bound : ∃ c, ∀ n, c ≤ n → n ∈ S := by
  obtain ⟨b, hb⟩ := S.cofinite.bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra h
  have : n ≤ b := hb (by exact h)
  omega

open Classical in
/-- The conductor: the least `c` with `[c, ∞) ⊆ S`. -/
noncomputable def cond : ℕ := Nat.find S.exists_bound

theorem mem_of_cond_le {n : ℕ} (h : S.cond ≤ n) : n ∈ S := by
  classical
  exact Nat.find_spec S.exists_bound n h

theorem cond_le {c : ℕ} (h : ∀ n, c ≤ n → n ∈ S) : S.cond ≤ c := by
  classical
  exact Nat.find_min' S.exists_bound h

theorem lt_cond {n : ℕ} (h : n ∉ S) : n < S.cond := by
  by_contra h'
  exact h (S.mem_of_cond_le (by omega))

open Classical in
/-- The left part `L = S ∩ [0, c)`. -/
noncomputable def left : Finset ℕ := (range S.cond).filter (· ∈ S)

@[simp] theorem mem_left {x : ℕ} : x ∈ S.left ↔ x < S.cond ∧ x ∈ S := by simp [left]

open Classical in
/-- The gaps of `S`. -/
noncomputable def gaps : Finset ℕ := (range S.cond).filter (· ∉ S)

@[simp] theorem mem_gaps {x : ℕ} : x ∈ S.gaps ↔ x ∉ S := by
  simp only [gaps, mem_filter, mem_range, and_iff_right_iff_imp]
  exact S.lt_cond

theorem card_left_add_card_gaps : S.left.card + S.gaps.card = S.cond := by
  classical
  have := card_filter_add_card_filter_not (s := range S.cond) (p := fun x => x ∈ S)
  simpa [left, gaps] using this

theorem exists_pos : ∃ n, 0 < n ∧ n ∈ S :=
  ⟨S.cond + 1, by omega, S.mem_of_cond_le (by omega)⟩

open Classical in
/-- The multiplicity: the least positive element. -/
noncomputable def mult : ℕ := Nat.find S.exists_pos

theorem mult_pos : 0 < S.mult := by
  classical
  exact (Nat.find_spec S.exists_pos).1

theorem mult_mem : S.mult ∈ S := by
  classical
  exact (Nat.find_spec S.exists_pos).2

variable {S} in
theorem mult_le {n : ℕ} (hn : n ∈ S) (h0 : n ≠ 0) : S.mult ≤ n := by
  classical
  exact Nat.find_min' S.exists_pos ⟨by omega, hn⟩

/-- `x` is primitive (a minimal generator): a nonzero element that is not a sum of two
nonzero elements of `S`. -/
def IsPrim (x : ℕ) : Prop :=
  x ∈ S ∧ x ≠ 0 ∧ ∀ a b, a ∈ S → b ∈ S → a + b = x → a = 0 ∨ b = 0

theorem IsPrim.le {x : ℕ} (h : S.IsPrim x) : x ≤ S.cond + S.mult := by
  by_contra hx
  have h1 := h.2.2 S.mult (x - S.mult) S.mult_mem (S.mem_of_cond_le (by omega)) (by omega)
  have := S.mult_pos
  omega

open Classical in
/-- The finite set of primitive elements. -/
noncomputable def prims : Finset ℕ := (range (S.cond + S.mult + 1)).filter S.IsPrim

@[simp] theorem mem_prims {x : ℕ} : x ∈ S.prims ↔ S.IsPrim x := by
  simp only [prims, mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => Nat.lt_succ_of_le (IsPrim.le S h)

/-- The embedding dimension `e`. -/
noncomputable def embDim : ℕ := S.prims.card

/-- **Wilf's inequality** `c ≤ e · |L|` for one numerical semigroup. -/
def WilfIneq : Prop := S.cond ≤ S.embDim * S.left.card

end NumSgp

namespace NumSgp
variable (S : NumSgp)

/-! ## Sanity checks for the definitions -/

/-- Every nonzero element is a primitive plus an element of `S`. -/
theorem exists_prim_add {x : ℕ} (hx : x ∈ S) (h0 : x ≠ 0) :
    ∃ p y, S.IsPrim p ∧ y ∈ S ∧ p + y = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hp : S.IsPrim x
    · exact ⟨x, 0, hp, S.zero_mem, rfl⟩
    · have : ∃ a b, a ∈ S ∧ b ∈ S ∧ a + b = x ∧ a ≠ 0 ∧ b ≠ 0 := by
        by_contra hcon
        apply hp
        refine ⟨hx, h0, fun a b ha hb hab => ?_⟩
        by_contra hne
        push Not at hne
        exact hcon ⟨a, b, ha, hb, hab, hne.1, hne.2⟩
      obtain ⟨a, b, ha, hb, hab, ha0, hb0⟩ := this
      obtain ⟨p, y, hp, hy, hpy⟩ := ih a (by omega) ha ha0
      exact ⟨p, y + b, hp, add_mem hy hb, by omega⟩

/-- Every generating set contains all primitives, so `embDim` is the size of the unique
minimal generating set. -/
theorem prims_subset_of_closure {A : Set ℕ} (hA : AddSubmonoid.closure A = S.carrier)
    {p : ℕ} (hp : S.IsPrim p) : p ∈ A := by
  have key : ∀ x ∈ AddSubmonoid.closure A, x = 0 ∨ ∃ a ∈ A, ∃ y ∈ S.carrier, a ≠ 0 ∧ a + y = x := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      by_cases h : x = 0
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, 0, S.carrier.zero_mem, h, rfl⟩
    | zero => exact Or.inl rfl
    | add x y hx hy ihx ihy =>
      rcases ihx with rfl | ⟨a, ha, z, hz, ha0, rfl⟩
      · rcases ihy with rfl | ⟨a, ha, z, hz, ha0, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, ha, z, hz, ha0, by omega⟩
      · exact Or.inr ⟨a, ha, z + y, S.carrier.add_mem hz (hA ▸ hy), ha0, by omega⟩
  rcases key p (hA ▸ hp.1) with h | ⟨a, ha, y, hy, ha0, hay⟩
  · exact absurd h hp.2.1
  · have hamem : a ∈ S.carrier := hA ▸ AddSubmonoid.subset_closure ha
    rcases hp.2.2 a y hamem hy hay with h | h
    · exact absurd h ha0
    · have : a = p := by omega
      exact this ▸ ha

theorem isPrim_mult : S.IsPrim S.mult := by
  refine ⟨S.mult_mem, S.mult_pos.ne', fun a b ha hb hab => ?_⟩
  by_contra h
  push Not at h
  have := mult_le ha h.1
  have := mult_le hb h.2
  have := S.mult_pos
  omega

theorem embDim_pos : 0 < S.embDim :=
  card_pos.2 ⟨S.mult, S.mem_prims.2 S.isPrim_mult⟩

end NumSgp
end Wilf
