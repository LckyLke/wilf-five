module

public import Wilf.Five.Cases
public import Wilf.Five.Signature

@[expose] public section
open Finset
namespace Wilf.Five
open R29

abbrev chosen (A : Stair4) := (shape A).choose

theorem actual_check (A : Stair4) :
    (allTo 14 fun k => (shape A).localCheck (k+1)) = true ∧
    (chosen A).target + 4*(chosen A).letters ≤ (shape A).addCharges 15 := by
  have h := Shape.finite_check (shape A) (stamp_le A _) (stamp_le A _) (stamp_le A _) (stamp_le A _)
  simpa only [Shape.check,shape_closed,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] using h

def special (C : Plan) (p : Word) : ℤ :=
  C.graph p + (if p.l = 1 then C.letters else 0)

theorem at_bin (A : Stair4) {i : ℕ} (hi : i ∈ Icc 1 15) (hu : bin i ∈ A.T) :
    allowed (chosen A).kind (pop i) ((shape A).low i) (pop i) (shape A |>.r i) = true ∧
    (shape A).charge i ≤ special (chosen A) (profile A (bin i)) := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hi
  have ha := of_allTo (actual_check A).1 (i-1) (by omega)
  rw [Nat.sub_add_cancel hl] at ha
  have he : (shape A).entry i ≠ 0 := fun h => (absent_iff A hh).mp h hu
  rw [Shape.localCheck,ite_eq_right he,Bool.and_eq_true] at ha
  refine ⟨ha.1,?_⟩
  have b := of_allTo ha.2 (cap A (bin i)) (min_le_right _ _)
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at b
  have hx : (shape A).pay i ((shape A).low i) ≤ (shape A).pay i (cap A (bin i)) := by
    refine b.resolve_left ?_
    rintro (z|⟨z,y⟩)
    · exact (not_lt.mpr (low_le A i)) z
    · exact y (by rw [entry_eq A hh,stamp,ite_eq_left hu,ite_eq_left z])
  rw [Shape.charge,ite_eq_right he]
  simpa only [special,profile,Plan.graph,pop_len,size_bin,↓reduceIte,
    Shape.pay,shape_out A hh,chosen] using hx

theorem allowed_lift {k s l h h' r r' : ℕ} (h0 : allowed k s h s r = true)
    (hs : 1 ≤ s) (hl : s ≤ l) (hr : r ≤ r') (hr' : r' ≤ 4-s) (he : l = s → h ≤ h' ∧ r' = r) :
    allowed k s h' l r' = true := by
  unfold allowed at h0 ⊢
  split_ifs at * <;> simp only [beq_iff_eq,bne_iff_ne,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h0 ⊢ <;> omega

theorem every_point (A : Stair4) {u : V4} (hu : u ∈ pts A) :
    (chosen A).Good (profile A u) := by
  apply valid (shape A).plan_valid.1 hu
  let i := number (square u)
  have he : bin i = square u := (bin_number _ (square_small u)).1
  have hz : 1 ≤ suppSize u := size_pos (mem_erase.mp hu).1
  have hs : pop i = suppSize u := by rw [← size_bin,he,size_square]
  have hi : i ∈ Icc 1 15 := by
    refine mem_Icc.mpr ⟨?_,(bin_number _ (square_small u)).2⟩
    by_contra! h
    rw [show i = 0 by omega,show pop 0 = 0 by decide] at hs
    omega
  have hbin : bin i ∈ A.T := by
    rw [he]; exact A.down (mem_erase.mp hu).2 (square_le u)
  have hf := (at_bin A hi hbin).1
  rw [hs,shape_out A (mem_Icc.mp hi).2,he] at hf
  apply allowed_lift hf hz (mass_feasible A u).2.1 (out_square A u) (out_bound A u)
  intro h
  have hh := low_le A i
  rw [he,square_eq h] at hh
  rw [square_eq h]
  exact ⟨hh,rfl⟩

theorem addCharges_eq (D : Shape) (k : ℕ) :
    D.addCharges k = ∑ i ∈ Icc 1 k, D.charge i := by
  induction k with
  | zero => simp [Shape.addCharges]
  | succ k ih =>
    have e : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [Shape.addCharges,ih,e,sum_insert (by simp),add_comm]

theorem graph_total (A : Stair4) :
    (chosen A).target + 4*(chosen A).letters ≤ ∑ u ∈ pts A, special (chosen A) (profile A u) := by
  have h := (actual_check A).2
  rw [addCharges_eq] at h
  let B := (Icc 1 15).filter fun i => bin i ∈ A.T
  let X := (pts A).filter fun u => len u = suppSize u
  let g := fun u => special (chosen A) (profile A u)
  have hb : ∑ i ∈ Icc 1 15, (shape A).charge i = ∑ i ∈ B, (shape A).charge i := by
    unfold B
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    split
    · rfl
    next hn => rw [Shape.charge,ite_eq_left ((absent_iff A (mem_Icc.mp hi).2).mpr hn)]
  rw [hb] at h
  have hx : ∑ u ∈ pts A, g u = ∑ u ∈ X, g u := by
    unfold X
    rw [sum_filter]
    refine sum_congr rfl fun u hu => ?_
    split
    · rfl
    next hn =>
      have h1 := size_pos (mem_erase.mp hu).1
      have h2 := (mass_feasible A u).2.1
      have hl : len u ≠ 1 := by omega
      simp [g,special,profile,Plan.graph,hn,hl]
  have eq : ∑ i ∈ B, g (bin i) = ∑ u ∈ X, g u := by
    refine sum_bij (fun i _ => bin i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      obtain ⟨hb,ht⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨bin_ne hb,ht⟩,by rw [pop_len,size_bin]⟩
    · intro i hi j hj he
      have ha := congrArg number he
      rwa [number_bin (mem_Icc.mp (mem_filter.mp hi).1).2,
        number_bin (mem_Icc.mp (mem_filter.mp hj).1).2] at ha
    · intro u hu
      obtain ⟨ha,hb⟩ := mem_filter.mp hu
      have small := square_small u
      rw [square_eq hb] at small
      obtain ⟨he,h15⟩ := bin_number u small
      have h1 : 1 ≤ number u := by
        by_contra! h
        rw [show number u = 0 by omega,bin_zero] at he
        exact (mem_erase.mp ha).1 he.symm
      exact ⟨number u,mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h15⟩,he.symm ▸ (mem_erase.mp ha).2⟩,he⟩
  change _ ≤ ∑ u ∈ pts A, g u
  rw [hx,← eq]
  exact h.trans (sum_le_sum fun i hi => (at_bin A (mem_filter.mp hi).1 (mem_filter.mp hi).2).2)

end Wilf.Five
