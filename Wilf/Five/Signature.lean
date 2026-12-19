module

public import Wilf.Five.Shapes

@[expose] public section
open Finset
namespace Wilf.Five
open R29

def stamp (A : Stair4) (i : ℕ) :=
  if bin i ∈ A.T then (if pop i = 3 then min (cap A (bin i)) 2 else 0)+1 else 0

def flag (A : Stair4) (i : ℕ) := decide (bin i ∈ A.T)

def shape (A : Stair4) : Shape :=
  ⟨flag A 15,flag A 3,flag A 5,flag A 6,flag A 9,flag A 10,flag A 12,
   stamp A 7,stamp A 11,stamp A 13,stamp A 14⟩

theorem stamp_le (A : Stair4) (i : ℕ) : stamp A i ≤ 3 := by
  unfold stamp
  split_ifs <;> omega

theorem single_mem (A : Stair4) {i : ℕ} (h : i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8) :
    bin i ∈ A.T := by
  have e : ∀ j : Dir, ∀ k : Dir, bin (2^j.val) k = Function.update (0 : V4) j 1 k := by
    decide +kernel
  have hh : ∀ j : Dir, bin (2^j.val) ∈ A.T := fun j => by
    rw [funext (e j)]; exact A.unit j
  rcases h with rfl|rfl|rfl|rfl
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · exact hh 3

theorem entry_eq (A : Stair4) {i : ℕ} (hi : i ≤ 15) : (shape A).entry i = stamp A i := by
  have h0 := A.zero
  have h1 := single_mem A (i := 1) (by simp)
  have h2 := single_mem A (i := 2) (by simp)
  have h4 := single_mem A (i := 4) (by simp)
  have h8 := single_mem A (i := 8) (by simp)
  have hu : ∀ k, pop k ≠ 3 → (flag A k).toNat = stamp A k := by
    intro k hk
    by_cases h : bin k ∈ A.T <;> simp [flag,stamp,hk,h]
  interval_cases i <;> first
    | rfl
    | exact hu _ (by decide)
    | norm_num [Shape.entry, stamp, h0,h1,h2,h4,h8,bin_zero,pop,digit]

theorem absent_iff (A : Stair4) {i : ℕ} (hi : i ≤ 15) :
    (shape A).entry i = 0 ↔ bin i ∉ A.T := by
  rw [entry_eq A hi]
  unfold stamp
  split <;> simp_all

theorem shape_closed (A : Stair4) : (shape A).closed = true := by
  have req : ∀ {i j : ℕ}, i ≤ 15 ∧ j ≤ 15 ∧ submask j i = true →
      (shape A).required i j = true := by
    intro i j h
    simp only [Shape.required, Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    by_cases hu : bin i ∈ A.T
    · apply Or.inr
      have hv := A.down hu (submask_le h.2.2)
      exact Nat.pos_of_ne_zero (fun e => (absent_iff A h.2.1).mp e hv)
    · exact Or.inl ((absent_iff A h.1).mpr hu)
  simp only [Shape.closed,Bool.and_eq_true]
  repeat' first | apply And.intro | exact req (by decide)

theorem shape_absent (A : Stair4) {i : ℕ} (hi : i ≤ 15) (j : Dir) :
    (shape A).absent i j.val = if j ∈ out A (bin i) then 1 else 0 := by
  rw [Shape.absent]
  change (if bin i j = 0 ∧ _ then _ else _) = _
  by_cases e : bin i j = 0
  · obtain ⟨he,hb⟩ := bin_add hi j e
    simp [e,he,absent_iff A hb]
  · simp [e]

theorem shape_out (A : Stair4) {i : ℕ} (hi : i ≤ 15) :
    (shape A).r i = (out A (bin i)).card := by
  have h : (out A (bin i)).card = ∑ j : Dir, if j ∈ out A (bin i) then 1 else 0 := by
    rw [← sum_filter]
    rw [show (univ.filter fun j => j ∈ out A (bin i)) = out A (bin i) by ext; simp, sum_const, smul_eq_mul, mul_one]
  rw [h]
  simp only [← shape_absent A hi,Fin.sum_univ_succ]
  simp [Shape.r,add_assoc]

theorem forced_le (A : Stair4) (i : ℕ) {k : ℕ} (hk : k ≤ 15) :
    (shape A).forced i k ≤ cap A (bin i) := by
  unfold Shape.forced
  split
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hsub := submask_le h.1
    have hpos : 0 < (shape A).entry k := h.2
    have hv : bin k ∈ A.T := by
      by_contra hn
      exact hpos.ne' ((absent_iff A hk).mpr hn)
    have hle := ht_distance hv hsub
    rw [pop_len,pop_len] at hle
    rw [entry_eq A hk,stamp,ite_eq_left hv]
    unfold cap
    split_ifs <;> omega
  · exact Nat.zero_le _

theorem low_le (A : Stair4) (i : ℕ) :
    (shape A).low i ≤ cap A (bin i) := by
  simp only [Shape.low,max_le_iff]
  repeat' first | apply And.intro | exact forced_le A i (by decide)

end Wilf.Five
