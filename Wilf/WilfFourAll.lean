module

public import Wilf.StairG13
public import Wilf.StairZ

/-!
# Wilf's inequality for embedding dimension 4

Every numerical semigroup of embedding dimension 4 satisfies Wilf's inequality.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

theorem Cls11.NL2_of_DN (H : S.Cls11 i j k) (hd : S.DN i j k) : S.NL2 i j k := by
  rcases hd with ⟨y, hy, h1, h2⟩ | ⟨z, hz1, hz2, h1, h2⟩
  · exact Or.inl ⟨y, hy, h1, h2, H.xi_ij hy⟩
  · exact Or.inr ⟨z, hz1, hz2, h1, h2, (H.xik_le z).2 (H.p11 hz2)⟩

theorem Cls11.zf (H : S.Cls11 i j k) : ZF S i j k (S.Zz i j k) where
  z1 := fun y hy hT z h1 h2 => H.Z1 hy hT h1 h2
  z2 := by
    have := H.Z2
    have := H.NRt_nonneg
    linarith
  z0 := fun hs => by
    have := H.Z0 hs
    have := H.NRt_nonneg
    linarith
  zN := fun hd => H.Z2N2 (H.NL2_of_DN hd)
  z3 := fun h1 h2 hd hx => H.Z3N10 h1 h2 (H.NL2_of_DN hd) hx
  z5 := fun ht => H.Z5 ht

/-- **Theorem G**: the bound for every tile with at least 13 points and a full-support minimal
non-member. -/
theorem Tile.main_g (hT : S.Tile p m) (hg : S.Pg) (hm13 : 13 ≤ S.T.card) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have hd : D3 (0 : Fin 3) 1 2 := by unfold D3; decide
  have g0 := S.gpos 0
  have g1 := S.gpos 1
  have g2 := S.gpos 2
  have two : ∀ {i j k : Fin 3}, D3 i j k → S.g i = 1 → S.g j = 1 → 2 ≤ S.g k →
      S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
    intro i j k h hi hj hk
    have H : S.Cls11 i j k := ⟨h, hi, hj, hk, hg⟩
    exact H.class_11c hT H.zf H.symm.zf H.partition hm13
  by_cases h0 : S.g 0 = 1 <;> by_cases h1 : S.g 1 = 1 <;> by_cases h2 : S.g 2 = 1
  · exact hT.class_111 hg (fun l => by fin_cases l <;> assumption) hm13
  · exact two hd h0 h1 (by omega)
  · exact two hd.jk h0 h2 (by omega)
  · exact hT.class_1bc hg hd.rot h0 (by omega) (by omega) hm13
  · exact two hd.rot h1 h2 (by omega)
  · exact hT.class_1bc hg hd.jk h1 (by omega) (by omega) hm13
  · exact hT.class_1bc hg hd h2 (by omega) (by omega) hm13
  · exact class_two hg (fun l => by fin_cases l <;> simp <;> omega) hm13

end Wilf.Stair

namespace Wilf.NumSgp

/-- **Wilf's inequality for embedding dimension 4**: `c ≤ 4 |L|` for every numerical semigroup
of embedding dimension 4. -/
theorem wilf_four (S : NumSgp) (he : S.embDim = 4) : S.WilfIneq := by
  by_cases hm : S.mult ≤ 12
  · exact S.wilf_of_mult_le_twelve hm
  · refine S.wilf_of_stair he fun σ St hSt hc => ?_
    by_cases hN : St.NoG
    · exact hN.main (stair_ax hSt) (by omega)
    · exact (stair_tile hSt).main_g (fun l => Stair.pred_g_mem hN l) (by omega)

end Wilf.NumSgp

/-! ## The same statement without the definitions of this library -/

open Classical in
/-- If at most four natural numbers generate a numerical semigroup with conductor `c`, then
`c ≤ 4 · #{x ∈ S : x < c}`. -/
theorem Wilf.wilf_four_plain (A : Finset ℕ) (hA : A.card ≤ 4)
    (hfin : ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite) (c : ℕ)
    (hc : IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c) :
    c ≤ 4 * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card := by
  let S : Wilf.NumSgp := ⟨AddSubmonoid.closure (A : Set ℕ), hfin⟩
  have hcond : S.cond = c :=
    le_antisymm (S.cond_le hc.1) (hc.2 fun n hn => S.mem_of_cond_le hn)
  have hsub : S.prims ⊆ A := fun p hp =>
    S.prims_subset_of_closure (A := (A : Set ℕ)) rfl (S.mem_prims.1 hp)
  have he : S.embDim ≤ 4 := (Finset.card_le_card hsub).trans hA
  have hleft : S.left = (Finset.range c).filter
      fun x => x ∈ AddSubmonoid.closure (A : Set ℕ) := by
    ext x
    rw [S.mem_left, hcond, Finset.mem_filter, Finset.mem_range]
    exact Iff.rfl
  have hW : S.WilfIneq := by
    rcases Nat.lt_or_ge S.embDim 4 with h | h
    · exact S.wilf_of_embDim_le_three (by omega)
    · exact S.wilf_four (le_antisymm he h)
  have h1 : c ≤ S.embDim * S.left.card := by rw [← hcond]; exact hW
  rw [← hleft]
  exact h1.trans (Nat.mul_le_mul_right _ he)
