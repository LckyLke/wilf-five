module

public import Wilf.Five.Profile

@[expose] public section
open Finset
namespace Wilf.Five
open R29

abbrev Tariff := ℕ → ℕ → ℕ → ℤ

def Admissible (f : Tariff) : Prop :=
  ∀ s l a b, a ≤ b-1 ∨ a = 4 ∧ b = 4 → f s l (b-1) ≤ f s l a

/-- Incoming value less outgoing value, including the zero vertex. -/
def balance (f g : Tariff) (p : Word) : ℤ :=
  let s := p.s
  let l := p.l
  let h := p.h
  let a := s - p.t
  let b := 4 - s - p.r
  (s : ℤ)*f s l h + (l : ℤ)*g s l h -
    ((a : ℤ)*f s (l+1) (h-1) +
     ((l-p.d+a : ℕ) : ℤ)*g s (l+1) (h-1) +
     (b : ℤ)*(f (s+1) (l+1) (h-1) + g (s+1) (l+1) (h-1)))

def enter (f g : Tariff) (A : Stair4) (v : V4) (i : Dir) :=
  f (suppSize v) (len v) (cap A v) + (v i : ℤ)*g (suppSize v) (len v) (cap A v)

def leave (f g : Tariff) (A : Stair4) (u : V4) (i : Dir) :=
  f (suppSize (addLetter u i)) (len u+1) (cap A u-1) +
  ((u i : ℤ)+1)*g (suppSize (addLetter u i)) (len u+1) (cap A u-1)

theorem incoming (f g : Tariff) (A : Stair4) (v : V4) :
    (∑ i, if 0 < v i then enter f g A v i else 0) =
    (suppSize v : ℤ)*f (suppSize v) (len v) (cap A v) +
      (len v : ℤ)*g (suppSize v) (len v) (cap A v) := by
  rw [← sum_filter]
  change (∑ i ∈ supp v, enter f g A v i) = _
  simp only [enter,sum_add_distrib,sum_const,nsmul_eq_mul,size_supp,← sum_mul,← Nat.cast_sum,len_supp]

theorem outgoing_formula (f g : Tariff) (A : Stair4) (u : V4) :
    (∑ i, if addLetter u i ∈ A.T then leave f g A u i else 0) =
    let p := profile A u
    let s := p.s
    let l := p.l
    let h := p.h
    let a := s - p.t
    let b := 4 - s - p.r
    (a : ℤ)*f s (l+1) (h-1) + ((l-p.d+a : ℕ) : ℤ)*g s (l+1) (h-1) +
    (b : ℤ)*(f (s+1) (l+1) (h-1) + g (s+1) (l+1) (h-1)) := by
  let X := supp u \ inn A u
  let Y := (univ \ supp u) \ out A u
  have hx : ∀ i, i ∈ X ↔ 0 < u i ∧ addLetter u i ∈ A.T := by
    intro i
    by_cases hi : u i = 0 <;> simp [X, hi, Nat.pos_of_ne_zero]
  have hy : ∀ i, i ∈ Y ↔ u i = 0 ∧ addLetter u i ∈ A.T := by
    intro i
    simp [Y]; tauto
  have eq : univ.filter (fun i => addLetter u i ∈ A.T) = X ∪ Y := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_union,hx,hy]
    by_cases h : u i = 0 <;> simp [h, Nat.pos_of_ne_zero]
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (Nat.ne_of_gt ((hx i).1 hi).1) ((hy i).1 hj).1
  have sumX : ∑ i ∈ X, u i = len u - massD A u := by
    have hu := sum_sdiff (inn_sub A u) (f := u)
    rw [mass_inn,len_supp] at hu
    exact Nat.eq_sub_of_add_eq hu
  have cx : X.card = suppSize u - (inn A u).card := card_sdiff_of_subset (inn_sub A u)
  have cy : Y.card = 4 - suppSize u - (out A u).card := by
    rw [show Y = _ from rfl, card_sdiff_of_subset (out_sub A u),
        card_sdiff_of_subset (subset_univ (supp u)),size_supp]
    rfl
  rw [← sum_filter,eq,sum_union dis]
  have ex : (∑ i ∈ X, leave f g A u i) =
      ∑ i ∈ X, (f (suppSize u) (len u+1) (cap A u-1)
        + ((u i : ℤ)+1)*g (suppSize u) (len u+1) (cap A u-1)) := by
    exact sum_congr rfl fun i hi => by simp only [leave,size_add,ite_eq_left ((hx i).mp hi).1]
  have ey : (∑ i ∈ Y, leave f g A u i) =
      ∑ _i ∈ Y, (f (suppSize u+1) (len u+1) (cap A u-1)
        + g (suppSize u+1) (len u+1) (cap A u-1)) := by
    exact sum_congr rfl fun i hi => by simp [leave,size_add,((hy i).mp hi).1]
  rw [ex,ey]
  simp only [profile, sum_add_distrib, ← sum_mul,sum_const,nsmul_eq_mul,← Nat.cast_sum,
    sumX,cx,cy, mul_one, Nat.cast_add]
  ring

theorem balance_nonneg (A : Stair4) {f g : Tariff} (hf : Admissible f) (hg : Admissible g) :
    0 ≤ ∑ u ∈ A.T, balance f g (profile A u) := by
  have hit : ∀ i : Dir, (∑ u ∈ A.T, if addLetter u i ∈ A.T then leave f g A u i else 0) ≤
      ∑ v ∈ A.T, if 0 < v i then enter f g A v i else 0 := by
    intro i
    rw [← reindex A i (fun v => enter f g A v i)]
    refine sum_le_sum fun u _ => ?_
    split
    next h =>
      have hc := cap_lt h
      unfold enter leave
      rw [len_add, show addLetter u i i = u i + 1 by simp [addLetter],Nat.cast_add,Nat.cast_one]
      exact add_le_add (hf _ _ _ _ hc) (mul_le_mul_of_nonneg_left (hg _ _ _ _ hc) (by positivity))
    · exact le_rfl
  have tot := sum_le_sum (s := univ) (fun i _ => hit i)
  rw [sum_comm, sum_comm (s := univ)] at tot
  simp only [incoming, outgoing_formula] at tot
  unfold balance
  dsimp only [profile] at tot ⊢
  rw [sum_sub_distrib]
  exact sub_nonneg.mpr tot

theorem rate_ok (f : ℕ → ℕ → Rate) : Admissible (Plan.rate f) := by
  intro s l a b h
  unfold Plan.rate
  split
  · unfold Rate.get
    split_ifs <;> omega
  · exact le_rfl

theorem flow_nonneg (A : Stair4) (C : Plan) :
    0 ≤ ∑ u ∈ pts A, C.flow (profile A u) := by
  have h := balance_nonneg A (rate_ok C.E) (rate_ok C.U)
  have hz : balance (Plan.rate C.E) (Plan.rate C.U) (profile A 0) = 0 := by
    simp [balance,profile,Plan.rate]
  rw [← sum_erase_add _ _ A.zero, hz,add_zero] at h
  exact h

def constF (C : Plan) : Tariff :=
  fun s _ _ => (if s = 1 then C.axes else -C.L (s-1)) + C.P s
def constG (C : Plan) : Tariff := fun s _ _ => -C.P s

theorem lines_bound (A : Stair4) (C : Plan) (hC : C.L 0 = 0) :
    4*C.axes ≤ ∑ u ∈ pts A, ((if (profile A u).s = 1 then ((profile A u).t : ℤ)*C.axes else 0)
      + C.lines (profile A u)) := by
  have h := balance_nonneg A (f := constF C) (g := constG C)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
  have hz : balance (constF C) (constG C) (profile A 0) = -(4*C.axes) := by
    simp [balance,profile,constF,constG]
  rw [← sum_erase_add _ _ A.zero,hz,← sub_eq_add_neg,sub_nonneg] at h
  refine h.trans_eq (sum_congr rfl fun u hu => ?_)
  have hp := size_pos (mem_erase.mp hu).1
  have hf := mass_feasible A u
  unfold feasible at hf
  have hle : massD A u ≤ len u := by omega
  have hn : suppSize u + 1 ≠ 1 := by omega
  simp only [profile,Plan.lines,balance,constF,constG,Nat.add_sub_cancel,
    hn,↓reduceIte,Nat.cast_add,Nat.cast_sub hle,Nat.cast_sub hf.1]
  by_cases h1 : suppSize u = 1
  · simp [h1,hC]; ring
  · simp [h1]; ring

end Wilf.Five
