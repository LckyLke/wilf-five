module

public import Mathlib
public import Wilf.Five.Stair

@[expose] public section

namespace Wilf.R29
open Finset
variable {n : ℕ}

def suppSize (u : VN n) : ℕ := (univ.filter fun i => 0 < u i).card

/-- Two comparable words in the same height layer are equal. -/
theorem ht_strict (A : StairN n) {u v : VN n} (hv : v ∈ A.T) (h : u < v) :
    A.ht v < A.ht u := by
  obtain ⟨z,hz,hvz,hs⟩ := A.exists_ht hv
  obtain ⟨i,hi⟩ : ∃ i, u i < v i := by
    by_contra! h'
    exact h.not_ge h'
  rw [← hs]
  refine lt_of_lt_of_le ?_ (A.le_ht hz (h.le.trans hvz))
  refine sum_lt_sum (fun j _ => Nat.sub_le_sub_left (h.le j) (z j)) ?_
  have hi' : v i ≤ z i := hvz i
  exact ⟨i, mem_univ i, by omega⟩

def exactLayer (A : StairN n) (s j : ℕ) :=
  A.T.filter fun u => suppSize u = s ∧ A.ht u = j

def upperLayer (A : StairN n) (s j : ℕ) :=
  A.T.filter fun u => suppSize u = s ∧ j ≤ A.ht u

theorem layer_axis (A : StairN n) (s j : ℕ) (i : Fin n) :
    (∑ u ∈ exactLayer A s j, u i) ≤
      ((upperLayer A s j).filter fun u => 0 < u i).card := by
  let L := exactLayer A s j
  let U := (upperLayer A s j).filter fun u => 0 < u i
  let B := L.sigma (fun u => range (u i))
  let f : (Σ _ : VN n, ℕ) → VN n := fun p => Function.update p.1 i (p.2+1)
  have he : B.card = ∑ u ∈ exactLayer A s j, u i := by
    simp [B, L, card_sigma]
  have hmap : ∀ p ∈ B, f p ∈ U := by
    rintro ⟨u,b⟩ hp
    obtain ⟨hu,hb⟩ := mem_sigma.mp hp
    obtain ⟨ht,hs,hj⟩ := mem_filter.mp hu
    have hbi : b < u i := mem_range.mp hb
    let x := Function.update u i (b+1)
    have hx : x ≤ u := by
      intro a
      by_cases ha : a = i
      · simpa [x,ha] using Nat.succ_le_of_lt hbi
      · simp [x,ha]
    have hxs : suppSize x = suppSize u := by
      have hh : ∀ a, 0 < x a ↔ 0 < u a := by
        intro a
        by_cases ha : a = i
        · simp [x, ha, show 0 < u i by omega]
        · simp [x,ha]
      simp only [suppSize, hh]
    have hxh : j ≤ A.ht x := by
      rcases hx.eq_or_lt with he'|hlt
      · rw [he',hj]
      · exact hj ▸ (ht_strict A ht hlt).le
    change x ∈ U
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨A.down ht hx, hxs.trans hs, hxh⟩, by simp [x]⟩
  have hinj : Set.InjOn f ↑B := by
    rintro ⟨u,b⟩ hu ⟨v,c⟩ hv h
    obtain ⟨huT,_,hju⟩ := mem_filter.mp (mem_sigma.mp hu).1
    obtain ⟨hvT,_,hjv⟩ := mem_filter.mp (mem_sigma.mp hv).1
    change A.ht u = j at hju
    change A.ht v = j at hjv
    have hoff : ∀ a, a ≠ i → u a = v a := by
      intro a ha
      simpa [f,ha] using congrFun h a
    have huv : u = v := by
      rcases le_total (u i) (v i) with hle|hle
      · have hm : u ≤ v := by
          intro a
          by_cases ha : a = i
          · exact ha.symm ▸ hle
          · exact (hoff a ha).le
        by_contra hne
        have : A.ht v < A.ht u := ht_strict A hvT (lt_of_le_of_ne hm hne)
        omega
      · have hm : v ≤ u := by
          intro a
          by_cases ha : a = i
          · exact ha.symm ▸ hle
          · exact (hoff a ha).ge
        by_contra hne
        have : A.ht u < A.ht v := ht_strict A huT (lt_of_le_of_ne hm (Ne.symm hne))
        omega
    have hbc : b = c := by simpa [f] using congrFun h i
    rw [huv,hbc]
  rw [← he]
  exact card_le_card_of_injOn f hmap hinj

/-- The antichain length inequality at each fixed support and height. -/
theorem layer_length (A : StairN n) (s j : ℕ) :
    (∑ u ∈ exactLayer A s j, ∑ i, u i) ≤ (upperLayer A s j).card * s := by
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ => layer_axis A s j i)).trans ?_
  simp only [card_filter]
  rw [sum_comm]
  have he : ∀ u ∈ upperLayer A s j, (∑ i, if 0 < u i then 1 else 0 : ℕ) = s := by
    intro u hu
    have hs := (mem_filter.mp hu).2.1
    simpa only [suppSize,card_filter] using hs
  rw [sum_congr rfl he, sum_const, smul_eq_mul]

/-- Exactly the numerical range of the missing positive mass d in the checker. -/
def feasible (s t l d : ℕ) : Prop :=
  t ≤ s ∧ s ≤ l ∧ t ≤ d ∧ d+s ≤ l+t ∧ (t=0 → d=0) ∧ (t=s → d=l)

/-- Extend local comparisons from lengths through nine. Only the two
    numerical increments in the proof are required. -/
theorem extend_nine (s t : ℕ) (P : ℕ → ℕ → Prop)
    (base : ∀ l d, feasible s t l d → l ≤ 9 → P l d)
    (inc0 : ∀ l d, feasible s t l d → 9 ≤ l → t < s → P l d → P (l+1) d)
    (inc1 : ∀ l d, feasible s t l d → 9 ≤ l → 0 < t → P l d → P (l+1) (d+1))
    (hs : s ≤ 4) (l d : ℕ) (hf : feasible s t l d) : P l d := by
  induction l generalizing d with
  | zero => exact base _ _ hf (by omega)
  | succ l ih =>
    by_cases h : l+1 ≤ 9
    · exact base _ _ hf h
    unfold feasible at hf
    by_cases hd : d = t
    · have hp : feasible s t l d := by unfold feasible; omega
      exact inc0 l d hp (by omega) (by omega) (ih _ hp)
    · have hp : feasible s t l (d-1) := by unfold feasible; omega
      have hi := inc1 l (d-1) hp (by omega) (by omega) (ih _ hp)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hi

end Wilf.R29
