module

public import Wilf.Five.Graph
public import Wilf.Five.Flow
public import Wilf.Five.Capacity
public import Wilf.Five.Bridge

@[expose] public section
open Finset
namespace Wilf.Five
open R29

theorem raw_bound (A : Stair4) (hm : 16 ≤ A.T.card) {p : Dir → ℕ}
    (tile : A.Tile p A.T.card) :
    (chosen A).rhs ≤ ∑ u ∈ pts A, (chosen A).cost (profile A u) := by
  let C := chosen A
  have hc : 15 ≤ (pts A).card := by
    unfold pts
    rw [card_erase_of_mem A.zero]
    omega
  have e0 : 15*(C.mass : ℤ) ≤ ∑ _u ∈ pts A, (C.mass : ℤ) := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have e1 := graph_total A
  change C.target + 4*C.letters ≤ ∑ u ∈ pts A, special C (profile A u) at e1
  have e2 := lines_bound A C (shape A).plan_valid.2.2
  have e3 := mul_le_mul_of_nonneg_right (shift_bound A tile) (show (0:ℤ) ≤ C.shift by positivity)
  have e4 := mul_le_mul_of_nonneg_right (step_bound A tile) (show (0:ℤ) ≤ C.step by positivity)
  have e5 := flow_nonneg A C
  have e6 := layer_nonneg A C 1 (by decide) (by decide)
  have e7 := layer_nonneg A C 2 (by decide) (by decide)
  have e8 := layer_nonneg A C 3 (by decide) (by decide)
  change C.rhs ≤ ∑ u ∈ pts A, C.cost (profile A u)
  rw [sum_mul] at e3 e4
  simp only [Plan.rhs, Plan.cost, special, sum_add_distrib, profile] at e1 e2 e5 e6 e7 e8 ⊢
  linarith only [e0,e1,e2,e3,e4,e5,e6,e7,e8]

namespace Plan

noncomputable def xR (C : Plan) (j : ℕ) : ℝ := (C.x j : ℝ)/1000

theorem sum9_eq (f : ℕ → ℕ) : sum9 f = ∑ j ∈ levels, f j := by
  have h := sum_range_add_sum_Ico f (show 1 ≤ 10 by decide)
  norm_num [sum_range_succ] at h
  unfold sum9 levels
  omega

theorem xR_sum (C : Plan) : (∑ j ∈ levels, C.xR j) = (sum9 C.x : ℝ)/1000 := by
  rw [sum9_eq,Nat.cast_sum,sum_div]
  rfl

theorem sq_eq (C : Plan) : squares C.xR = (C.sq : ℝ)/1000000 := by
  rw [sq,sum9_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [xR,Nat.cast_pow]
  ring

theorem credit_eq (C : Plan) (b : ℕ) : reward C.xR b = (C.credit b : ℝ)/1000 := by
  rw [credit,sum9_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [xR]

theorem real_point (C : Plan) (A : Stair4) (u : V4) (hg : C.Good (profile A u)) :
    (C.cost (profile A u) : ℝ)/2000000 ≤ localValue C.xR (A.mu u) (A.ht u) := by
  have h : (C.cost (profile A u) : ℝ) ≤ C.limit (profile A u) := by
    exact_mod_cast (show C.cost (profile A u) ≤ C.limit (profile A u) from hg)
  rw [limit,mu_profile] at h
  rw [localValue,credit_eq,sq_eq]
  have e : (profile A u).h = min (A.ht u) 4 := rfl
  rw [e] at h
  push_cast at h ⊢
  linarith only [h]

theorem real_constant (C : Plan) (h : C.Margin) :
    squares C.xR / 2 + (∑ j ∈ levels, C.xR j) / 2 + 9/128 - 237/250 <
      (C.rhs : ℝ) / 2000000 := by
  have h' : (C.sq : ℝ) + 1000*(sum9 C.x : ℝ) + 140625 < (C.rhs : ℝ) + 1896000 := by
    unfold Margin at h
    exact_mod_cast h
  rw [sq_eq,xR_sum]
  linarith only [h']

end Plan

/-- The arithmetic and combinatorial certificate for every canonical tile of size at least 16.
    All rows are combined into a single integer-valued local function, then rescaled. -/
noncomputable def supply (A : Stair4) (hm : 16 ≤ A.T.card) {p : Dir → ℕ}
    (tile : A.Tile p A.T.card) : Certificate A where
  x := (chosen A).xR
  rows := {0}
  term := fun _ u => ((chosen A).cost (profile A u) : ℝ) / 2000000
  rhs := fun _ => ((chosen A).rhs : ℝ) / 2000000
  lower := by
    intro i _
    rw [← sum_div,← Int.cast_sum]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (raw_bound A hm tile)) (by norm_num)
  point := by
    intro u hu
    rw [sum_singleton]
    exact (chosen A).real_point A u (every_point A hu)
  constant := by
    rw [sum_singleton]
    exact (chosen A).real_constant (shape A).plan_valid.2.1

end Wilf.Five
