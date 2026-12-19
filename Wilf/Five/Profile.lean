module

public import Wilf.Five.Numeric
public import Wilf.Five.Edges

@[expose] public section
open Finset
namespace Wilf.Five
open R29

abbrev Dir := Fin 4

def len (u : V4) := ∑ i, u i
def supp (u : V4) := univ.filter (fun i => 0 < u i)
def miss (A : Stair4) (u : V4) := univ.filter (fun i => addLetter u i ∉ A.T)
def inn (A : Stair4) (u : V4) := (miss A u).filter fun i => 0 < u i
def out (A : Stair4) (u : V4) := (miss A u).filter fun i => u i = 0
def massD (A : Stair4) (u : V4) := ∑ i ∈ miss A u, u i
def cap (A : Stair4) (u : V4) := min (A.ht u) 4
def profile (A : Stair4) (u : V4) : Word :=
  ⟨suppSize u, cap A u, len u, (inn A u).card, (out A u).card, massD A u⟩

abbrev pts (A : Stair4) := A.T.erase 0

variable {A : Stair4} {u v : V4} {i : Dir}

@[simp] theorem mem_supp : i ∈ supp u ↔ 0 < u i := by simp [supp]
@[simp] theorem mem_miss : i ∈ miss A u ↔ addLetter u i ∉ A.T := by simp [miss]
@[simp] theorem mem_inn : i ∈ inn A u ↔ addLetter u i ∉ A.T ∧ 0 < u i := by simp [inn]
@[simp] theorem mem_out : i ∈ out A u ↔ addLetter u i ∉ A.T ∧ u i = 0 := by simp [out]
@[simp] theorem size_supp (u : V4) : (supp u).card = suppSize u := rfl
@[simp] theorem len_zero : len 0 = 0 := by simp [len]
@[simp] theorem size_zero : suppSize (0 : V4) = 0 := by simp [suppSize]
@[simp] theorem miss_zero (A : Stair4) : miss A 0 = ∅ := by
  ext i
  simp [addLetter, A.unit i]
@[simp] theorem inn_zero (A : Stair4) : inn A 0 = ∅ := by simp [inn]
@[simp] theorem out_zero (A : Stair4) : out A 0 = ∅ := by simp [out]
@[simp] theorem mass_zero (A : Stair4) : massD A 0 = 0 := by simp [massD]

theorem size_le (u : V4) : suppSize u ≤ 4 := by
  simpa using card_le_univ (supp u)
theorem size_pos (hu : u ≠ 0) : 1 ≤ suppSize u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact card_pos.mpr ⟨i,mem_supp.mpr (Nat.pos_of_ne_zero hi)⟩

theorem len_supp (u : V4) : ∑ i ∈ supp u, u i = len u := by
  rw [supp,sum_filter]
  exact sum_congr rfl fun i _ => by split <;> omega
theorem mass_inn (A : Stair4) (u : V4) : ∑ i ∈ inn A u, u i = massD A u := by
  rw [inn,sum_filter]
  exact sum_congr rfl fun i _ => by split <;> omega
theorem inn_sub (A : Stair4) (u : V4) : inn A u ⊆ supp u := by
  intro i hi
  exact mem_supp.mpr (mem_inn.mp hi).2
theorem out_sub (A : Stair4) (u : V4) : out A u ⊆ univ \ supp u := by
  intro i hi
  simp [(mem_out.mp hi).2]
theorem miss_count (A : Stair4) (u : V4) :
    (inn A u).card + (out A u).card = (miss A u).card := by
  simpa [inn,out] using card_filter_add_card_filter_not (s := miss A u) (p := fun i => 0 < u i)
theorem out_bound (A : Stair4) (u : V4) : (out A u).card ≤ 4-suppSize u := by
  simpa [card_sdiff_of_subset (subset_univ (supp u))] using card_le_card (out_sub A u)

theorem mass_feasible (A : Stair4) (u : V4) :
    feasible (suppSize u) (inn A u).card (len u) (massD A u) := by
  have sub := inn_sub A u
  have hm := card_le_card sub
  have hpos : ∀ s ⊆ supp u, s.card ≤ ∑ i ∈ s, u i := by
    intro s hs
    simpa using sum_le_sum (s := s) (f := fun _ => 1) (g := u)
      (fun i hi => mem_supp.mp (hs hi))
  have h0 := hpos (supp u) (by exact Subset.rfl)
  have h1 := hpos (inn A u) sub
  have h2 := hpos (supp u \ inn A u) sdiff_subset
  have h3 := sum_sdiff sub (f := u)
  rw [card_sdiff_of_subset sub] at h2
  simp only [size_supp,len_supp,mass_inn] at hm h0 h1 h2 h3
  refine ⟨hm,h0,h1,by omega,?_,?_⟩
  · intro h
    rw [← mass_inn,card_eq_zero.mp h,sum_empty]
  · intro h
    have hu := eq_of_subset_of_card_le sub (by rw [size_supp,h])
    rw [← mass_inn,hu,len_supp]

theorem mu_profile (A : Stair4) (u : V4) : (profile A u).b = A.mu u := by
  change (inn A u).card + (out A u).card + massD A u = ∑ i ∈ miss A u, (u i+1)
  simp [miss_count,sum_add_distrib,massD,add_comm]
theorem terminal (hu : u ∈ A.T) :
    (inn A u).card + (out A u).card = 4 ↔ cap A u = 0 := by
  rw [miss_count]
  have hfull : (miss A u).card = 4 ↔ miss A u = univ := by
    simpa using (card_eq_iff_eq_univ (s := miss A u))
  rw [hfull]
  constructor
  · intro h
    by_cases hm : u ∈ A.mx
    · simp [cap,A.ht_eq_zero_of_mx hm]
    obtain ⟨v,hv,hle,hne⟩ : ∃ v ∈ A.T, u ≤ v ∧ v ≠ u := by
      by_contra! h'
      exact hm (A.mem_mx.mpr ⟨hu,h'⟩)
    obtain ⟨i,hi⟩ : ∃ i, u i < v i := by
      by_contra! h'
      exact hne (le_antisymm h' hle)
    have hno := mem_miss.mp (show i ∈ miss A u by rw [h]; simp)
    exact (hno (A.down hv (by
      intro j
      by_cases hj : j = i
      · simpa [addLetter,hj] using Nat.succ_le_of_lt hi
      · simpa [addLetter,hj] using hle j))).elim
  · intro h
    ext i
    simp only [mem_miss,mem_univ,iff_true]
    intro hx
    have := ht_step A hx
    unfold cap at h
    omega

theorem valid {C : Plan} (hc : checked C = true) (hu : u ∈ pts A)
    (ha : allowed C.kind (suppSize u) (cap A u) (len u) (out A u).card = true) :
    C.Good (profile A u) :=
  Plan.local_good hc (size_pos (mem_erase.mp hu).1) (size_le u) (min_le_right _ _)
    (out_bound A u) (terminal (mem_erase.mp hu).2) ha (mass_feasible A u)

theorem len_update (u : V4) (i : Dir) (a : ℕ) :
    len (Function.update u i a) + u i = len u + a := by
  have h : ∀ j ∈ univ.erase i, Function.update u i a j = u j :=
    fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  unfold len
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ u (mem_univ i),
    sum_congr rfl h, Function.update_self]
  exact Nat.add_right_comm _ _ _

@[simp] theorem len_add (u : V4) (i : Dir) : len (addLetter u i) = len u + 1 := by
  have := len_update u i (u i+1)
  unfold addLetter
  omega

theorem supp_update (u : V4) (i : Dir) (a : ℕ) (ha : 0 < a) :
    supp (Function.update u i a) = insert i (supp u) := by
  ext j
  by_cases e : j = i
  · simp [e,ha]
  · simp [e]

theorem size_add (u : V4) (i : Dir) :
    suppSize (addLetter u i) = if 0 < u i then suppSize u else suppSize u + 1 := by
  rw [← size_supp, addLetter,supp_update _ _ _ (by omega)]
  split
  next h => rw [insert_eq_of_mem (mem_supp.mpr h),size_supp]
  next h => rw [card_insert_of_notMem (mt mem_supp.mp h),size_supp]

theorem cap_lt (hv : addLetter u i ∈ A.T) :
    cap A (addLetter u i) ≤ cap A u - 1 ∨ cap A (addLetter u i) = 4 ∧ cap A u = 4 := by
  have := ht_step A hv
  unfold cap
  omega

end Wilf.Five
