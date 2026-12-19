module

public import Wilf.Apery

/-!
# Consequences of the degree criterion
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- The elements of `D` that use `x` as a summand in the decomposition `C`. -/
noncomputable def Decomp.users {S : NumSgp} (C : S.Decomp) (x : ℕ) : Finset ℕ :=
  S.decs.filter fun w => C.f w = x ∨ C.g w = x

theorem Decomp.deg_le {S : NumSgp} (C : S.Decomp) (x : ℕ) :
    (S.decs.filter (C.f · = x)).card + (S.decs.filter (C.g · = x)).card
      ≤ (C.users x).card + if 2 * x ∈ S.decs then 1 else 0 := by
  classical
  rw [← card_union_add_card_inter, ← filter_or]
  refine Nat.add_le_add le_rfl ?_
  have hsub : S.decs.filter (C.f · = x) ∩ S.decs.filter (C.g · = x)
      ⊆ if 2 * x ∈ S.decs then {2 * x} else ∅ := by
    intro w hw
    simp only [mem_inter, mem_filter] at hw
    have hadd := C.add w hw.1.1
    have h2 : w = 2 * x := by omega
    rw [ite_eq_left (by rw [← h2]; exact hw.1.1), h2]
    exact mem_singleton_self _
  refine (card_le_card hsub).trans ?_
  split <;> simp

/-- Users of `x` inject into any set that contains all the partners. -/
theorem Decomp.card_users_le {S : NumSgp} (C : S.Decomp) (x : ℕ) (T : Finset ℕ)
    (hT : ∀ w ∈ C.users x, w - x ∈ T) : (C.users x).card ≤ T.card := by
  refine card_le_card_of_injOn (fun w => w - x) hT ?_
  intro w hw v hv h
  simp only [Decomp.users, coe_filter, Set.mem_ofPred_eq] at hw hv
  have h1 := C.add w hw.1
  have h2 := C.add v hv.1
  have h3 : x ≤ w := by omega
  have h4 : x ≤ v := by omega
  simp only at h
  omega

/-- A decomposition whose first part is always primitive exists. -/
theorem exists_decomp : ∃ C : S.Decomp, ∀ w ∈ S.decs, S.IsPrim (C.f w) := by
  have h : ∀ w ∈ S.decs, ∃ p y, S.IsPrim p ∧ y ∈ S ∧ p + y = w ∧ y ≠ 0 := by
    intro w hw
    obtain ⟨hap, h0, hnp⟩ := S.mem_decs.1 hw
    obtain ⟨p, y, hp, hy, hpy⟩ := S.exists_prim_add hap.1 h0
    refine ⟨p, y, hp, hy, hpy, ?_⟩
    rintro rfl
    exact hnp (by rw [← hpy, Nat.add_zero]; exact hp)
  choose! f g hf hg hadd hg0 using h
  exact ⟨⟨f, g, fun w hw => (hf w hw).1, hg, fun w hw => (hf w hw).2.1, hg0, hadd⟩, hf⟩

theorem Decomp.part_ap {S : NumSgp} (C : S.Decomp) {w : ℕ} (hw : w ∈ S.decs) :
    S.IsAp (C.f w) ∧ S.IsAp (C.g w) ∧ C.f w < S.cond ∧ C.g w < S.cond :=
  parts (S.mem_decs.1 hw).1 (C.f_mem w hw) (C.g_mem w hw) (C.f_ne w hw) (C.g_ne w hw)
    (C.add w hw)

theorem card_prims_erase : (S.prims.erase S.mult).card = S.embDim - 1 :=
  card_erase_of_mem (S.mem_prims.2 S.isPrim_mult)

open Classical in
/-- **Primitive degree criterion.** Decompose each `w ∈ D` as primitive + rest. If each
primitive `p` is used by few `w` (at most `e`, where `2p` counts twice), Wilf's inequality
holds. There is no condition on the decomposable elements. -/
theorem wilf_of_prim_decomp (C : S.Decomp) (hC : ∀ w ∈ S.decs, S.IsPrim (C.f w))
    (h : ∀ p, S.IsPrim p → p ≠ S.mult →
      (C.users p).card + (if 2 * p ∈ S.decs then 1 else 0) ≤ S.embDim) : S.WilfIneq := by
  apply S.wilf_of_decomp C
  intro x hx
  obtain ⟨hx0, hxap⟩ : x ≠ 0 ∧ S.IsAp x := by simpa using hx
  by_cases hp : S.IsPrim x
  · have h1 := C.deg_le x
    have h2 := h x hp hxap.ne_mult
    refine le_trans ?_ (Nat.le_add_right _ _)
    by_cases h3 : 2 * x ∈ S.decs
    · rw [ite_eq_left h3] at h1 h2
      exact h1.trans h2
    · rw [ite_eq_right h3] at h1 h2
      exact h1.trans h2
  · have h1 : S.decs.filter (C.f · = x) = ∅ := by
      rw [filter_eq_empty_iff]
      intro w hw hfx
      exact hp (hfx ▸ hC w hw)
    have h2 : (S.decs.filter (C.g · = x)).card ≤ (S.prims.erase S.mult).card := by
      refine card_le_card_of_injOn C.f ?_ ?_
      · intro w hw
        simp only [coe_filter, Set.mem_ofPred_eq] at hw
        simp only [mem_coe, mem_erase, mem_prims]
        exact ⟨(C.part_ap hw.1).1.ne_mult, hC w hw.1⟩
      · intro w hw v hv hwv
        simp only [coe_filter, Set.mem_ofPred_eq] at hw hv
        have := C.add w hw.1
        have := C.add v hv.1
        omega
    rw [h1, card_empty, S.card_prims_erase] at *
    omega

open Classical in
/-- **Count criterion.** If each primitive `p ≠ m` divides at most `e - 1` elements of `D`
(in the sense `w - p ∈ S`), Wilf's inequality holds. -/
theorem wilf_of_count
    (h : ∀ p, S.IsPrim p → p ≠ S.mult →
      (S.decs.filter fun w => ∃ y, y ∈ S ∧ p + y = w).card + 1 ≤ S.embDim) : S.WilfIneq := by
  obtain ⟨C, hC⟩ := S.exists_decomp
  refine S.wilf_of_prim_decomp C hC fun p hp hpm => ?_
  have h1 : (C.users p).card ≤ (S.decs.filter fun w => ∃ y, y ∈ S ∧ p + y = w).card := by
    apply card_le_card
    intro w hw
    simp only [Decomp.users, mem_filter] at hw ⊢
    refine ⟨hw.1, ?_⟩
    have := C.add w hw.1
    rcases hw.2 with h | h
    · exact ⟨C.g w, C.g_mem w hw.1, by omega⟩
    · exact ⟨C.f w, C.f_mem w hw.1, by omega⟩
  have := h p hp hpm
  split <;> omega

/-- **Length criterion.** If each decomposable Apéry element is a sum of two primitives, Wilf's
inequality holds. There is no bound on `c`, `m` or `e`. -/
theorem wilf_of_length_two
    (h : ∀ w ∈ S.decs, ∃ p p', S.IsPrim p ∧ S.IsPrim p' ∧ p + p' = w) : S.WilfIneq := by
  classical
  choose! f g hf hg hadd using h
  let C : S.Decomp := ⟨f, g, fun w hw => (hf w hw).1, fun w hw => (hg w hw).1,
    fun w hw => (hf w hw).2.1, fun w hw => (hg w hw).2.1, hadd⟩
  refine S.wilf_of_prim_decomp C hf fun p hp hpm => ?_
  have h1 := C.card_users_le p (S.prims.erase S.mult) (by
    intro w hw
    simp only [Decomp.users, mem_filter] at hw
    have hap := C.part_ap hw.1
    have hw' := hadd w hw.1
    simp only [mem_erase, mem_prims]
    rcases hw.2 with h | h
    · have : w - p = g w := by simp only [C] at h; omega
      rw [this]
      exact ⟨hap.2.1.ne_mult, hg w hw.1⟩
    · have : w - p = f w := by simp only [C] at h; omega
      rw [this]
      exact ⟨hap.1.ne_mult, hf w hw.1⟩)
  rw [S.card_prims_erase] at h1
  have := S.embDim_pos
  split <;> omega

/-- **Kaplan's case** `c ≤ 2m`. -/
theorem wilf_of_cond_le_two_mult (hc : S.cond ≤ 2 * S.mult) : S.WilfIneq := by
  apply S.wilf_of_length_two
  intro w hw
  obtain ⟨C, hC⟩ := S.exists_decomp
  refine ⟨C.f w, C.g w, hC w hw, ?_, C.add w hw⟩
  refine ⟨C.g_mem w hw, C.g_ne w hw, fun a b ha hb hab => ?_⟩
  by_contra hne
  push Not at hne
  have h1 := mult_le ha hne.1
  have h2 := mult_le hb hne.2
  have h3 := mult_le (C.f_mem w hw) (C.f_ne w hw)
  have h4 := C.add w hw
  have h5 := IsAp.lt S (S.mem_decs.1 hw).1
  omega

/-- The case `m < 2e`. -/
theorem wilf_of_mult_lt (h : S.mult < 2 * S.embDim) : S.WilfIneq := by
  classical
  apply S.wilf_of_count
  intro p _ _
  have h1 := S.embDim_add_card_decs
  have h2 := card_filter_le S.decs fun w => ∃ y, y ∈ S ∧ p + y = w
  omega

/-- The case `m = 2e`, `e ≥ 4`. -/
theorem wilf_of_mult_eq (h : S.mult = 2 * S.embDim) (he : 4 ≤ S.embDim) : S.WilfIneq := by
  classical
  have hcard := S.embDim_add_card_decs
  obtain ⟨C, -⟩ := S.exists_decomp
  have hmem : ∀ w ∈ S.decs, C.f w ∈ S.ap.erase 0 ∧ C.g w ∈ S.ap.erase 0 := fun w hw => by
    have := C.part_ap hw
    simp [C.f_ne w hw, C.g_ne w hw, this.1, this.2.1]
  have hkey : ∀ w ∈ S.decs, S.q ≤ S.d (C.f w) + S.d (C.g w) + 1 := fun w hw => by
    obtain ⟨-, -, h1, h2⟩ := C.part_ap hw
    have h3 := S.key_ineq h1 h2 (by rw [C.add w hw]; exact IsAp.lt S (S.mem_decs.1 hw).1)
    have : S.df (C.f w + C.g w) ≤ 1 := by unfold df; split <;> omega
    omega
  have hthree : ∀ x ∈ S.ap.erase 0, ∀ y ∈ S.ap.erase 0, ∀ z ∈ S.ap.erase 0,
      x ≠ y → x ≠ z → y ≠ z → S.d x + S.d y + S.d z ≤ ∑ x ∈ S.ap.erase 0, S.d x := by
    intro x hx y hy z hz hxy hxz hyz
    have hsub : ({x, y, z} : Finset ℕ) ⊆ S.ap.erase 0 := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have := sum_le_sum_of_subset (f := S.d) hsub
    rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton] at this
    omega
  have hq : S.q ≤ ∑ x ∈ S.ap.erase 0, S.d x := by
    by_cases hall : ∀ w ∈ S.decs, C.f w = C.g w
    · obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := two_lt_card.1 (by omega : 2 < S.decs.card)
      have e1 := hall u hu
      have e2 := hall v hv
      have e3 := hall w hw
      have a1 := C.add u hu
      have a2 := C.add v hv
      have a3 := C.add w hw
      have k1 := hkey u hu
      have k2 := hkey v hv
      have k3 := S.d_pos (C.part_ap hw).2.2.1
      have := hthree _ (hmem u hu).1 _ (hmem v hv).1 _ (hmem w hw).1 (by omega) (by omega)
        (by omega)
      rw [← e1] at k1
      rw [← e2] at k2
      omega
    · push Not at hall
      obtain ⟨w, hw, hne⟩ := hall
      have hz : ∃ z ∈ S.ap.erase 0, z < S.cond ∧ z ≠ C.f w ∧ z ≠ C.g w := by
        by_contra hcon
        push Not at hcon
        have hval : ∀ v ∈ S.decs, v ∈ ({2 * C.f w, C.f w + C.g w, 2 * C.g w} : Finset ℕ) := by
          intro v hv
          have a1 := C.add v hv
          have b1 := hcon _ (hmem v hv).1 (C.part_ap hv).2.2.1
          have b2 := hcon _ (hmem v hv).2 (C.part_ap hv).2.2.2
          simp only [mem_insert, mem_singleton]
          by_cases c1 : C.f v = C.f w <;> by_cases c2 : C.g v = C.f w
          · omega
          · have := b2 c2; omega
          · have := b1 c1; omega
          · have := b1 c1; have := b2 c2; omega
        have := card_le_card hval
        have h3 : ({2 * C.f w, C.f w + C.g w, 2 * C.g w} : Finset ℕ).card ≤ 3 := card_le_three
        omega
      obtain ⟨z, hz, hzc, hz1, hz2⟩ := hz
      have k1 := hkey w hw
      have k2 := S.d_pos hzc
      have := hthree _ (hmem w hw).1 _ (hmem w hw).2 z hz hne hz1.symm hz2.symm
      omega
  apply S.wilf_of_sum
  have hD : S.decs.card = S.embDim := by omega
  rw [hD, Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ hq).trans (Nat.le_add_right _ _)

/-- **Sammartano's theorem**: Wilf's inequality holds if `m ≤ 2e`. -/
theorem wilf_of_mult_le (h : S.mult ≤ 2 * S.embDim) : S.WilfIneq := by
  rcases Nat.lt_or_ge S.embDim 4 with he | he
  · exact S.wilf_of_embDim_le_three (by omega)
  · rcases Nat.lt_or_ge S.mult (2 * S.embDim) with h1 | h1
    · exact S.wilf_of_mult_lt h1
    · exact S.wilf_of_mult_eq (by omega) he

end Wilf.NumSgp
