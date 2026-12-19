module

public import Wilf.Five.Counts
public import Wilf.Five.Struct

@[expose] public section
open Finset
namespace Wilf.Five
open R29

variable {A : Stair4} {u v : V4} {i j : Dir}

theorem size_four (u : V4) : suppSize u = 4 ↔ ∀ i, 0 < u i := by
  have he : suppSize u = 4 ↔ supp u = univ := by
    simpa using (card_eq_iff_eq_univ (s := supp u))
  rw [he,eq_univ_iff_forall]
  simp

theorem ln_anti (A : Stair4) (i : Dir) (h : u ≤ v) : A.ln i v ≤ A.ln i u := by
  by_contra! h'
  have hv := A.lt_ln.mp h'
  have hu : Function.update u i (A.ln i u) ∈ A.T := by
    apply A.down hv
    intro k
    by_cases hk : k = i
    · simp [hk]
    · simpa [hk] using h k
  exact (lt_irrefl _) (A.lt_ln.mpr hu)

theorem minimal_outside (hv : v ∉ A.T) : ∃ g ≤ v, A.MinNon g := by
  let B := (Iic v).filter fun z => z ∉ A.T
  obtain ⟨g,hg,hmin⟩ := exists_min_image B len ⟨v,by simp [B,hv]⟩
  obtain ⟨hle,ho⟩ := mem_filter.mp hg
  have h := mem_Iic.mp hle
  refine ⟨g,h,ho,?_⟩
  intro l hl
  by_contra hm
  have hu : Function.update g l (g l-1) ∈ B := mem_filter.mpr
    ⟨mem_Iic.mpr ((StairN.update_le_self (by omega : g l-1 ≤ g l)).trans h),hm⟩
  have hlen := len_update g l (g l-1)
  have := hmin _ hu
  omega

def free (A : Stair4) (i : Dir) (u : V4) :=
  univ.filter fun j => j ≠ i ∧ A.ln i (Function.update u j 0) = A.ln i u

theorem blocked (hu : u ∈ A.T) (he : free A i u = ∅) :
    ∃ g, A.MinNon g ∧ (∀ j, g j ≠ 0) ∧ ∀ j, j ≠ i → g j ≤ u j := by
  obtain ⟨g,hg,hm⟩ := minimal_outside (A.top_succ_not_mem hu i)
  have hgi : g i = A.ln i u := by
    have hh := hg i
    rw [Function.update_self,A.top_self] at hh
    have hb := A.coord_lt_ln hu i
    by_contra hn
    apply hm.1
    apply A.down (A.top_mem hu i).1
    intro j
    by_cases hj : j = i
    · subst j; rw [A.top_self]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ A.ln i u)] at hh
      exact Nat.le_sub_one_of_lt (lt_of_le_of_ne hh hn)
    · simpa only [Function.update_of_ne hj] using hg j
  have hsub : ∀ j, j ≠ i → g j ≤ u j := by
    intro j hj
    simpa only [Function.update_of_ne hj,A.top_ne hj] using hg j
  refine ⟨g,hm,?_,hsub⟩
  intro j hj
  by_cases hji : j = i
  · subst j; have := A.coord_lt_ln hu i; omega
  have hle : Function.update u j 0 ≤ u := StairN.update_le_self (Nat.zero_le _)
  have hlt : A.ln i u < A.ln i (Function.update u j 0) := by
    refine lt_of_le_of_ne (ln_anti A i hle) ?_
    intro h
    have : j ∈ free A i u := mem_filter.mpr ⟨mem_univ _,hji,h.symm⟩
    simp [he] at this
  apply hm.1
  apply A.down (A.lt_ln.mp hlt)
  intro k
  by_cases hki : k = i
  · subst k; rw [Function.update_self,hgi]
  rw [Function.update_of_ne hki]
  by_cases hkj : k = j
  · subst k; simp [hj]
  rw [Function.update_of_ne hkj]
  exact hsub k hki

theorem good_count {p : Dir → ℕ} (tile : A.Tile p A.T.card) (hu : u ∈ A.T) :
    3 ≤ (univ.filter fun i => (free A i u).Nonempty).card := by
  have h : (univ.filter fun i => ¬(free A i u).Nonempty).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    by_contra hne
    obtain ⟨g,hg,hf,hl⟩ := blocked hu (not_nonempty_iff_eq_empty.mp (mem_filter.mp hi).2)
    obtain ⟨g',hg',hf',hl'⟩ := blocked hu (not_nonempty_iff_eq_empty.mp (mem_filter.mp hj).2)
    have hgg := StairN.MinNon.full_unique tile (by decide) hg hg' hf hf'
    subst g'
    apply hg.1
    apply A.down hu
    intro k
    by_cases hk : k = i
    · exact hl' k (hk ▸ hne)
    · exact hl k hk
  have e := card_filter_add_card_filter_not (s := univ) (p := fun i => (free A i u).Nonempty)
  rw [card_univ,Fintype.card_fin] at e
  omega

def sources (A : Stair4) (i : Dir) :=
  A.T.filter fun u => suppSize u = 4 ∧ (free A i u).Nonempty

def first (A : Stair4) (i : Dir) (u : V4) :=
  if h : (free A i u).Nonempty then (free A i u).min' h else i

def move (A : Stair4) (i : Dir) (u : V4) : V4 :=
  Function.update u (first A i u) (u (first A i u)-1)

theorem first_prop (hu : u ∈ sources A i) :
    first A i u ≠ i ∧ A.ln i (Function.update u (first A i u) 0) = A.ln i u ∧
    ∀ j ∈ free A i u, first A i u ≤ j := by
  have h := (mem_filter.mp hu).2.2
  rw [first,dite_eq_left h]
  have e := (mem_filter.mp (min'_mem _ h)).2
  exact ⟨e.1,e.2, fun _ hj => min'_le _ _ hj⟩

theorem move_le (A : Stair4) (i : Dir) (u : V4) : move A i u ≤ u :=
  StairN.update_le_self (Nat.sub_le _ _)

theorem move_ln (hu : u ∈ sources A i) : A.ln i (move A i u) = A.ln i u := by
  refine le_antisymm ?_ (ln_anti A i (move_le A i u))
  exact (ln_anti A i (StairN.update_mono (Nat.zero_le _))).trans_eq (first_prop hu).2.1

theorem first_compare (hu : u ∈ sources A i) (hv : v ∈ sources A i)
    (e : move A i u = move A i v) : first A i v ≤ first A i u := by
  obtain ⟨hne,hf,_⟩ := first_prop hu
  apply (first_prop hv).2.2
  refine mem_filter.mpr ⟨mem_univ _,hne,le_antisymm ?_ (ln_anti A i
    (StairN.update_le_self (Nat.zero_le _)))⟩
  have h : Function.update (move A i v) (first A i u) 0 =
      Function.update u (first A i u) 0 := by
    rw [← e,move,Function.update_idem]
  have hle : Function.update (move A i v) (first A i u) 0 ≤
      Function.update v (first A i u) 0 := by
    intro k
    by_cases hk : k = first A i u
    · simp [hk]
    · simpa only [Function.update_of_ne hk] using move_le A i v k
  have := ln_anti A i hle
  rwa [h,hf,← move_ln hu,e,move_ln hv] at this

theorem move_inj (A : Stair4) (i : Dir) : Set.InjOn (move A i) ↑(sources A i) := by
  intro u hu v hv e
  have h := le_antisymm (first_compare hv hu e.symm) (first_compare hu hv e)
  unfold move at e
  rw [h] at e
  exact StairN.update_pred_inj
    (Nat.ne_of_gt ((size_four u).mp (mem_filter.mp hu).2.1 _))
    (Nat.ne_of_gt ((size_four v).mp (mem_filter.mp hv).2.1 _)) e

end Wilf.Five
