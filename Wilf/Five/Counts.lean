module

public import Wilf.Five.Profile
public import Wilf.Five.Marks

@[expose] public section

namespace Wilf.Five
open R29 Finset

theorem nz_sum {A : Stair4} {f : V4 → ℤ} (hz : f 0 = 0) :
    ∑ u ∈ pts A, f u = ∑ u ∈ A.T, f u := by
  simpa only [hz, add_zero] using sum_erase_add _ f A.zero

theorem z_nonneg (A : Stair4) (s j : ℕ) (hj : 0 < j) (hj' : j < 4) :
    0 ≤ ∑ u ∈ pts A, zVal s j (profile A u) := by
  have hz : zVal s j (profile A 0) = 0 := by
    simp [zVal,profile]; omega
  rw [nz_sum hz]
  have e : ∀ u : V4, zVal s j (profile A u) =
      (if suppSize u = s ∧ j ≤ A.ht u then (s : ℤ) else 0) -
      (if suppSize u = s ∧ A.ht u = j then (len u : ℤ) else 0) := by
    intro u
    simp only [profile,cap,zVal]
    split_ifs <;> omega
  simp only [e,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,← Nat.cast_sum]
  apply sub_nonneg.mpr
  exact_mod_cast layer_length A s j

theorem layer_nonneg (A : Stair4) (C : Plan) (j : ℕ) (hj : 0 < j) (hj' : j < 4) :
    0 ≤ ∑ u ∈ pts A, C.layer j (profile A u) := by
  have h : 0 ≤ ∑ i ∈ range 5, (C.Z i j : ℤ) * ∑ u ∈ pts A, zVal i j (profile A u) :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (z_nonneg A i j hj hj')
  simp only [mul_sum] at h
  rw [sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun u _ => ?_)
  rw [sum_eq_single (profile A u).s]
  · rfl
  · intro i _ hi
    simp [zVal, Ne.symm hi]
  · intro hn
    have := size_le u
    exact (hn (mem_range.mpr (show suppSize u < 5 by omega))).elim

def choices (A : Stair4) (u : V4) : Finset Dir :=
  if miss A u = ∅ then univ \ supp u else if (miss A u).card = 1 then out A u else ∅

theorem choice_spec {A : Stair4} {u : V4} {i : Dir} (h : i ∈ choices A u) :
    u i = 0 ∧ ∀ j, j ≠ i → addLetter u j ∈ A.T := by
  unfold choices at h
  split_ifs at h with e he
  · refine ⟨by simpa using h, fun j _ => ?_⟩
    by_contra hn
    have := mem_miss.mpr hn
    simp [e] at this
  · obtain ⟨hno,h0⟩ := mem_out.mp h
    refine ⟨h0,fun j hji => ?_⟩
    by_contra hn
    exact hji (card_le_one.mp he.le _ (mem_miss.mpr hn) _ (mem_miss.mpr hno))
  · simp at h

theorem mark_count (A : Stair4) (u : V4) :
    marks (suppSize u) (inn A u).card (out A u).card =
      (if miss A u = ∅ then 1 else 0) + (choices A u).card := by
  have hc := miss_count A u
  have hle := size_le u
  have he : miss A u = ∅ ↔ (miss A u).card = 0 := card_eq_zero.symm
  by_cases hm : miss A u = ∅
  · have hh := he.mp hm
    rw [marks,choices,ite_eq_left hm,ite_eq_left hm,ite_eq_left (hc.trans hh),
      card_sdiff_of_subset (subset_univ (supp u)),size_supp,card_univ,Fintype.card_fin]
    omega
  · have hh := mt he.mpr hm
    rw [marks,choices,ite_eq_right hm,ite_eq_right hm,ite_eq_right (by omega :
      ¬ (inn A u).card + (out A u).card = 0)]
    by_cases h : (miss A u).card = 1
    · rw [ite_eq_left h]; split_ifs <;> omega
    · rw [ite_eq_right h,card_empty]; split_ifs <;> omega

theorem mark_total (A : Stair4) {p : Dir → ℕ} (tile : A.Tile p A.T.card) :
    (∑ u ∈ A.T, marks (suppSize u) (inn A u).card (out A u).card) ≤ A.T.card := by
  let m := A.T.card
  have hm : 0 < m := card_pos.mpr ⟨0,A.zero⟩
  let : NeZero m := ⟨hm.ne'⟩
  let F := A.T.filter fun u => miss A u = ∅
  let emb : (Σ _ : V4, Dir) ↪ V4 × Dir :=
    ⟨fun a => (a.1,a.2), by rintro ⟨a,b⟩ ⟨c,d⟩; simp⟩
  let D := (A.T.sigma (choices A)).map emb
  let w := fun u => (StairN.wt p u : ZMod m)
  have hinj : Set.InjOn w ↑A.T := by
    intro u hu v hv e
    have h := congrArg ZMod.val e
    simp only [w,ZMod.val_natCast] at h
    exact tile.inj _ hu _ hv h
  have hstep : ∀ u i, w (Function.update u i (u i+1)) = w u + (p i : ZMod m) := by
    intro u i
    have h := StairN.wt_update p u i (u i+1)
    rw [Nat.add_mul,one_mul] at h
    have e : StairN.wt p (Function.update u i (u i+1)) = StairN.wt p u + p i := by omega
    simp [w,e]
  have hF : ∀ u ∈ F, u ∈ A.T ∧ ∀ i, addLetter u i ∈ A.T := by
    intro u hu
    obtain ⟨hu,h⟩ := mem_filter.mp hu
    refine ⟨hu,fun i => ?_⟩
    by_contra hn
    have := mem_miss.mpr hn
    simp [h] at this
  have hD : ∀ z ∈ D, z.1 ∈ A.T ∧ z.1 z.2 = 0 ∧ ∀ i, i ≠ z.2 → addLetter z.1 i ∈ A.T := by
    intro z hz
    obtain ⟨⟨u,i⟩,hi,rfl⟩ := mem_map.mp hz
    exact ⟨(mem_sigma.mp hi).1, choice_spec (mem_sigma.mp hi).2⟩
  have h := R27.marks A.T F D w (fun i => (p i : ZMod m)) hinj hstep hF hD
  rw [ZMod.card, show D = _ from rfl, card_map,card_sigma] at h
  simp only [mark_count,sum_add_distrib,← card_filter]
  exact h

theorem shift_bound (A : Stair4) {p : Dir → ℕ} (tile : A.Tile p A.T.card) :
    4 ≤ ∑ u ∈ pts A, (1 - (marks (suppSize u) (inn A u).card (out A u).card : ℤ)) := by
  have h := mark_total A tile
  rw [← sum_erase_add _ _ A.zero] at h
  simp only [inn_zero,out_zero,size_zero,card_empty,show marks 0 0 0 = 5 by decide] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum]
  unfold pts
  rw [card_erase_of_mem A.zero]
  omega

end Wilf.Five
