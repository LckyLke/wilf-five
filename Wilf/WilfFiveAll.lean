module

public import Wilf.WilfFourAll
public import Wilf.Five.Assembly

/-!
# Wilf's inequality for embedding dimension five

The semigroup statement includes the stronger integer estimate
250 (5 |L| - c) ≥ m - 237. The last theorem uses only Mathlib definitions.
-/

@[expose] public section

namespace Wilf.NumSgp

theorem wilf_five_bound (S : NumSgp) (he : S.embDim = 5) :
    S.WilfIneq ∧ S.mult + 250*S.cond ≤ 1250*S.left.card + 237 := by
  apply R29.wilf_of_certificate S he
  intro hm σ A hA
  have hc := stairN_card hA
  have ht := stairN_tile hA
  exact ⟨Five.supply A (by rwa [hc]) (p := fun i => (σ i).val) (by rw [hc]; exact ht)⟩

/-- Wilf's inequality for every numerical semigroup of embedding dimension five. -/
theorem wilf_five (S : NumSgp) (he : S.embDim = 5) : S.WilfIneq :=
  (S.wilf_five_bound he).1

theorem wilf_five_strict (S : NumSgp) (he : S.embDim = 5) (hm : 238 ≤ S.mult) :
    S.cond < S.embDim * S.left.card := by
  have h := (S.wilf_five_bound he).2
  rw [he]
  omega

theorem wilf_le_five (S : NumSgp) (he : S.embDim ≤ 5) : S.WilfIneq := by
  rcases Nat.lt_or_ge S.embDim 4 with h | h
  · exact S.wilf_of_embDim_le_three (by omega)
  rcases Nat.eq_or_lt_of_le h with e|e
  · exact S.wilf_four e.symm
  · exact S.wilf_five (by omega)

end Wilf.NumSgp

open Classical in
/-- For any set A of at most five natural numbers generating a cofinite
additive submonoid, its conductor is at most the size of A times the
number of elements below the conductor. Take A minimal for Wilf's inequality. -/
theorem Wilf.wilf_five_plain (A : Finset ℕ) (hA : A.card ≤ 5)
    (hfin : ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite) (c : ℕ)
    (hc : IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c) :
    c ≤ A.card * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card := by
  let S : Wilf.NumSgp := ⟨AddSubmonoid.closure (A : Set ℕ), hfin⟩
  have hcond : S.cond = c :=
    le_antisymm (S.cond_le hc.1) (hc.2 fun n hn => S.mem_of_cond_le hn)
  have hsub : S.prims ⊆ A := fun p hp =>
    S.prims_subset_of_closure (A := (A : Set ℕ)) rfl (S.mem_prims.1 hp)
  have he : S.embDim ≤ A.card := Finset.card_le_card hsub
  have hleft : S.left = (Finset.range c).filter
      fun x => x ∈ AddSubmonoid.closure (A : Set ℕ) := by
    ext x
    rw [S.mem_left, hcond, Finset.mem_filter, Finset.mem_range]
    exact Iff.rfl
  have h1 : c ≤ S.embDim * S.left.card := by
    rw [← hcond]
    exact S.wilf_le_five (he.trans hA)
  rw [← hleft]
  exact h1.trans (Nat.mul_le_mul_right _ he)
