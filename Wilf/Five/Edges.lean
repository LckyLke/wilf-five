module

public import Mathlib
public import Wilf.Five.Stair

@[expose] public section

/-! Edges in any finite dimension. Targets can be chosen by an arbitrary
predicate, for instance their length and support. -/

namespace Wilf.R29
open Finset
variable {n : ℕ}

def addLetter (u : VN n) (i : Fin n) : VN n :=
  Function.update u i (u i + 1)

theorem ht_step (A : StairN n) {u : VN n} {i : Fin n}
    (hu : addLetter u i ∈ A.T) : A.ht (addLetter u i) < A.ht u := by
  obtain ⟨v,hv,hv',hv''⟩ := A.exists_ht hu
  have hle : u ≤ addLetter u i := by
    intro k
    by_cases h : k = i
    · simp [addLetter, h]
    · simp [addLetter, h]
  rw [← hv'']
  refine lt_of_lt_of_le ?_ (A.le_ht hv (hle.trans hv'))
  refine sum_lt_sum (fun k _ => Nat.sub_le_sub_left (hle k) (v k)) ?_
  refine ⟨i, mem_univ i, ?_⟩
  have hi := hv' i
  simp only [addLetter, Function.update_self] at hi ⊢
  omega

/-- Reindex the edges of a single direction by their targets. -/
theorem reindex {R : Type} [AddCommMonoid R] (A : StairN n) (i : Fin n) (g : VN n → R) :
    (∑ u ∈ A.T, if addLetter u i ∈ A.T then g (addLetter u i) else 0) =
    ∑ v ∈ A.T, if 0 < v i then g v else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun u _ => addLetter u i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).2, by simp [addLetter]⟩
  · intro u _ v _ h
    funext j
    have e := congrFun h j
    by_cases hj : j = i
    · simpa [addLetter,hj] using e
    · simpa [addLetter,hj] using e
  · intro v hv
    obtain ⟨ht,hp⟩ := mem_filter.mp hv
    let u : VN n := Function.update v i (v i - 1)
    have h : addLetter u i = v := by
      funext j
      by_cases hj : j = i
      · simp [u,addLetter,hj,Nat.sub_add_cancel hp]
      · simp [u,addLetter,hj]
    have hle : u ≤ v := by
      intro j
      by_cases hj : j = i
      · simp [u,hj]
      · simp [u,hj]
    exact ⟨u,mem_filter.mpr ⟨A.down ht hle, h.symm ▸ ht⟩,h⟩

def contribution (weighted : Bool) (v : VN n) (i : Fin n) : ℕ :=
  if weighted then v i else 1

def total (weighted : Bool) (v : VN n) : ℕ :=
  if weighted then ∑ i, v i else (univ.filter fun i => 0 < v i).card

theorem total_eq (weighted : Bool) (v : VN n) :
    (∑ i, if 0 < v i then contribution weighted v i else 0) = total weighted v := by
  cases weighted
  · simp [contribution,total]
  · simp only [contribution, total, ↓reduceIte]
    refine sum_congr rfl fun i _ => ?_
    split <;> omega

variable (A : StairN n) (weighted : Bool) (F : VN n → Prop) [DecidablePred F]

def outgoing (u : VN n) : ℕ :=
  ∑ i, if addLetter u i ∈ A.T then
    (if F (addLetter u i) then contribution weighted (addLetter u i) i else 0) else 0

/-- Includes both exact edge rows by specialization of F. -/
theorem edge_eq :
    (∑ u ∈ A.T, outgoing A weighted F u) = ∑ v ∈ A.T.filter F, total weighted v := by
  unfold outgoing
  rw [sum_comm]
  have h := fun i => reindex A i (fun v => if F v then contribution weighted v i else 0)
  rw [sum_congr rfl (fun i _ => h i), sum_comm, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : F v
  · simpa [hv] using total_eq weighted v
  · simp [hv]

/-- Sources at capped height at most j, restricting the right hand side
    to targets at capped height strictly below j, for j below the cap. -/
theorem edge_le (j cap : ℕ) (hj : j < cap) :
    (∑ u ∈ A.T.filter (fun u => min (A.ht u) cap ≤ j), outgoing A weighted F u) ≤
    ∑ v ∈ A.T.filter (fun v => F v ∧ min (A.ht v) cap < j), total weighted v := by
  rw [← edge_eq A weighted (fun v => F v ∧ min (A.ht v) cap < j), sum_filter]
  refine sum_le_sum fun u _ => ?_
  split
  next hu =>
    unfold outgoing
    refine sum_le_sum fun i _ => ?_
    by_cases hi : addLetter u i ∈ A.T
    · have hstep := ht_step A hi
      have ht : min (A.ht (addLetter u i)) cap < j := by omega
      simp [hi, ht]
    · simp [hi]
  · exact Nat.zero_le _

end Wilf.R29
