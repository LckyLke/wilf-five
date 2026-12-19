module

public import Wilf.Five.Step

@[expose] public section
open Finset
namespace Wilf.Five
open R29

variable {A : Stair4} {u : V4} {i : Dir}

def slots (A : Stair4) (i : Dir) (v : V4) :=
  if 3 ≤ suppSize v ∧ 0 < cap A v ∧ i ∈ miss A v then v i else 0

def locate (A : Stair4) (i : Dir) (u : V4) : Σ _ : V4, ℕ :=
  ⟨A.top i (move A i u), u i-1⟩

theorem slot_pos (hu : u ∈ sources A i) :
    locate A i u ∈ A.T.sigma (fun v => range (slots A i v)) := by
  let j := first A i u
  let x := move A i u
  let v := A.top i x
  have ht := (mem_filter.mp hu).1
  have hf := (size_four u).mp (mem_filter.mp hu).2.1
  have hx : x ∈ A.T := A.down ht (move_le A i u)
  have hv : v ∈ A.T := (A.top_mem hx i).1
  have hji : j ≠ i := (first_prop hu).1
  have e : v i = A.ln i u - 1 := by rw [show v = A.top i (move A i u) from rfl, A.top_self, move_ln hu]
  have hle : x ≤ v := (A.top_mem hx i).2
  have hs : 3 ≤ suppSize v := by
    have hs' : univ.erase j ⊆ supp v := by
      intro k hk
      apply mem_supp.mpr
      refine lt_of_lt_of_le ?_ (hle k)
      simpa only [x,move,Function.update_of_ne (show k ≠ first A i u from (mem_erase.mp hk).1)]
        using hf k
    simpa using card_le_card hs'
  have he : addLetter v j = A.top i u := by
    funext k
    by_cases hkj : k = j
    · subst k
      have ex : v j = u j-1 := by
        rw [show v = A.top i x from rfl,A.top_ne hji]
        exact Function.update_self _ _ _
      rw [addLetter, Function.update_self,ex,A.top_ne hji,Nat.sub_add_cancel (hf j)]
    rw [addLetter,Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst k; rw [e,A.top_self]
    rw [show v = A.top i x from rfl,A.top_ne hki,A.top_ne hki]
    exact Function.update_of_ne hkj _ _
  have hh : 0 < cap A v := by
    have h := ht_step A (show addLetter v j ∈ A.T by rw [he]; exact (A.top_mem ht i).1)
    unfold cap
    omega
  have hm : i ∈ miss A v := mem_miss.mpr (A.top_succ_not_mem hx i)
  apply mem_sigma.mpr
  refine ⟨hv,mem_range.mpr ?_⟩
  change u i-1 < slots A i v
  rw [slots,ite_eq_left ⟨hs,hh,hm⟩,e]
  have h1 := A.coord_lt_ln ht i
  have h2 := hf i
  omega

theorem slot_inj (A : Stair4) (i : Dir) : Set.InjOn (locate A i) ↑(sources A i) := by
  intro u hu v hv e
  have h : A.top i (move A i u) = A.top i (move A i v) := congrArg Sigma.fst e
  have he : u i - 1 = v i - 1 := congrArg (fun x : Σ _ : V4, ℕ => x.2) e
  have h1 := (size_four u).mp (mem_filter.mp hu).2.1 i
  have h2 := (size_four v).mp (mem_filter.mp hv).2.1 i
  apply move_inj A i hu hv
  funext k
  by_cases hk : k = i
  · subst k
    simp only [move,Function.update_of_ne (first_prop hu).1.symm,
      Function.update_of_ne (first_prop hv).1.symm]
    omega
  simpa only [A.top_ne hk] using congrFun h k

theorem slot_count (A : Stair4) (i : Dir) :
    (sources A i).card ≤ ∑ v ∈ A.T, slots A i v := by
  have h : (sources A i).card ≤ (A.T.sigma fun v => range (slots A i v)).card :=
    card_le_card_of_injOn (locate A i) (fun _ hu => slot_pos hu) (slot_inj A i)
  simpa only [card_sigma,card_range] using h

theorem total_slots (A : Stair4) (u : V4) :
    (∑ i, slots A i u) = if 3 ≤ suppSize u ∧ 0 < cap A u then massD A u else 0 := by
  by_cases h : 3 ≤ suppSize u ∧ 0 < cap A u
  · rw [ite_eq_left h,massD]
    have he : ∀ i, slots A i u = if i ∈ miss A u then u i else 0 := by
      intro i; simp [slots,h.1,h.2]
    simp only [he,← sum_filter]
    simp [miss]
  · exact (sum_eq_zero fun i _ => by
        unfold slots
        split
        next ht => exact (h ⟨ht.1,ht.2.1⟩).elim
        · rfl).trans (ite_eq_right h).symm

theorem step_bound (A : Stair4) {p : Dir → ℕ} (tile : A.Tile p A.T.card) :
    0 ≤ ∑ u ∈ pts A, stepVal (suppSize u) (cap A u) (massD A u) := by
  have h : (∑ u ∈ A.T, if suppSize u = 4 then 3 else 0 : ℕ) ≤ ∑ i, (sources A i).card := by
    simp only [sources,card_filter]
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun u hu => ?_
    by_cases h : suppSize u = 4
    · simpa only [h, true_and, ↓reduceIte, card_filter] using good_count tile hu
    · simp [h]
  have h' := h.trans (sum_le_sum (s := univ) (fun i _ => slot_count A i))
  rw [sum_comm (s := univ)] at h'
  simp only [total_slots] at h'
  have hz : stepVal (suppSize (0 : V4)) (cap A 0) (massD A 0) = 0 := by simp [stepVal]
  rw [nz_sum (f := fun u => stepVal (suppSize u) (cap A u) (massD A u)) hz]
  simp only [stepVal,sum_sub_distrib]
  apply sub_nonneg.mpr
  exact_mod_cast h'

end Wilf.Five
