module

public import Wilf.Five.Reduce

@[expose] public section

/-!
# The layer cake over all line ends (`e = 5`, and every `n`)

For a staircase `T ⊆ ℕⁿ` with `m = |T|`, weights `p` with `p_i ≥ m + 1`, `w ≤ M` on `T`,
`s(u) = M - w(u)` and `S = ∑_u ∑_l s(top_l u) = ∑_t μ(t) s(t)` (`StairN.Dst`):

* `Ka v = #{t ∈ T : μ(t) ≥ v}` (all points of `T`, not only `Max`),
  `Ja r = ∑_{v ∈ [1, r)} C(Ka v, 2)`, `Jafull = Ja (max μ + 1)` (the full layer cake);
* `StairN.dst_ge_Ja`: if `s` is injective modulo `m` on `T` (a tile), then
  `m Q + Ja r ≤ S`.
  Proof: `s(u) ≥ (m + 1) ht(u) ≥ m ht(u)` gives `s(u) ≥ m ht(u) + (s(u) mod m)`;
  the residues `s(u) mod m` are pairwise distinct, so `∑ μ(t) (s(t) mod m) ≥ Ja` (layer cake).
* `NumSgp.wilf_of_stair_allN` / `NumSgp.wilf_of_stair_all5`: the staircase inequality
  `(e - 2) m (m - 1) ≤ 2 (m Q + Jafull)` (or the old one with `(m + 1) Q + Jfull`) implies Wilf.
* `NumSgp.wilf_of_tile_all5`: the tile form (every tile of size `m`, weights `p_l ≥ m + 1`,
  `w ≤ c + m - 1`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Wilf.StairN

variable {n : ℕ} (S : StairN n)

/-- The number of points of `T` with `μ ≥ v`. -/
def Ka (v : ℕ) : ℕ := (S.T.filter fun t => v ≤ S.mu t).card

/-- The layer cake over all points of `T`: `∑_{v ∈ [1, r)} C(Ka v, 2)`. -/
def Ja (r : ℕ) : ℕ := ∑ v ∈ Ico 1 r, Stair.C2 (S.Ka v)

/-- The full layer cake over all points (all terms with `v > max μ` vanish). -/
def Jafull : ℕ := S.Ja (S.T.sup S.mu + 1)

variable {S}

/-- The residues mod `m` of `M - w` are injective on `T` if the weights are (tile). -/
theorem sub_mod_inj {p : Fin n → ℕ} {M m : ℕ} (hM : ∀ u ∈ S.T, wt p u ≤ M)
    (hT : ∀ u ∈ S.T, ∀ v ∈ S.T, wt p u % m = wt p v % m → u = v)
    {u v : VN n} (hu : u ∈ S.T) (hv : v ∈ S.T)
    (h : (M - wt p u) % m = (M - wt p v) % m) : u = v := by
  refine hT u hu v hv ?_
  have a1 := hM u hu
  have a2 := hM v hv
  have e1 : (M - wt p u) + wt p u = (M - wt p v) + wt p v := by omega
  have h1 : (M - wt p u) + wt p u ≡ (M - wt p v) + wt p v [MOD m] := by rw [e1]
  exact Nat.ModEq.add_left_cancel h h1

/-- `s ≥ m ht + (s mod m)` from `s ≥ m ht`. -/
theorem le_of_mul_le {m h s : ℕ} (hs : m * h ≤ s) : m * h + s % m ≤ s := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  · have h1 : h ≤ s / m := (Nat.le_div_iff_mul_le h0).2 (by rw [Nat.mul_comm]; exact hs)
    have h2 := Nat.div_add_mod s m
    have h3 : m * h ≤ m * (s / m) := Nat.mul_le_mul_left m h1
    omega

/-- **The layer cake over all line ends**: for a tile (`s = M - w` injective mod `m = |T|`),
`m Q + Ja r ≤ ∑_u ∑_l s(top_l u)`, for every truncation `r`. -/
theorem dst_ge_Ja {p : Fin n → ℕ} {M : ℕ} (hp : ∀ i, S.T.card + 1 ≤ p i)
    (hM : ∀ u ∈ S.T, wt p u ≤ M)
    (hinj : ∀ u ∈ S.T, ∀ v ∈ S.T, wt p u % S.T.card = wt p v % S.T.card → u = v) (r : ℕ) :
    S.T.card * S.Q + S.Ja r ≤ S.Dst p M := by
  set m := S.T.card with hmdef
  set ρ : VN n → ℕ := fun t => (M - wt p t) % m with hρ
  -- pointwise: s(t) ≥ m ht(t) + ρ(t)
  have hpt : ∀ t ∈ S.T, m * S.ht t + ρ t ≤ M - wt p t := by
    intro t ht
    have h1 := S.wt_ht hp hM ht
    have h2 : m * S.ht t ≤ M - wt p t := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ m)) h1
    exact le_of_mul_le h2
  have hsum : m * S.Q + ∑ t ∈ S.T, S.mu t * ρ t ≤ S.Dst p M := by
    rw [S.dst_eq_sum_mu, S.Q_eq_sum_mu, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    calc m * (S.mu t * S.ht t) + S.mu t * ρ t = S.mu t * (m * S.ht t + ρ t) := by ring
      _ ≤ S.mu t * (M - wt p t) := Nat.mul_le_mul_left _ (hpt t ht)
  -- layer cake
  have hlc : S.Ja r ≤ ∑ t ∈ S.T, S.mu t * ρ t := by
    unfold Ja
    have a1 : ∀ v ∈ Ico 1 r, Stair.C2 (S.Ka v) ≤ ∑ t ∈ S.T, if v ≤ S.mu t then ρ t else 0 := by
      intro v _
      rw [← sum_filter]
      refine sum_ge_C2 _ _ fun t ht u hu he => ?_
      exact sub_mod_inj hM hinj (mem_filter.1 (mem_coe.1 ht)).1 (mem_filter.1 (mem_coe.1 hu)).1 he
    refine (sum_le_sum a1).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have : (Ico 1 r).filter (fun v => v ≤ S.mu t) ⊆ Ico 1 (S.mu t + 1) := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_Ico.2 ⟨(mem_Ico.1 h1).1, by omega⟩
    have := card_le_card this
    simpa using this
  omega

end StairN

namespace NumSgp

variable {S : NumSgp} {n : ℕ}

/-- **The all-line-ends bound for the staircase of a semigroup**: `m Q + Ja r ≤ S`. -/
theorem stairN_dst_ge_Ja {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) (r : ℕ) :
    St.T.card * St.Q + St.Ja r ≤ St.Dst (fun i => (σ i).1) (S.cond + S.mult - 1) := by
  have hcardT := stairN_card hSt
  have hT := stairN_tile hSt
  refine St.dst_ge_Ja (fun i => ?_) (fun u hu => stairN_wt_le hSt hu)
    (fun u hu v hv h => hT.inj u hu v hv (by rw [hcardT] at h; exact h)) r
  rw [hcardT]; exact S.gen_gt (σ i)

/-- **Reduction for every `e = n + 1`, both staircase bounds**: if for the staircase of `S`
either `(e - 2) m (m - 1) ≤ 2 ((m + 1) Q + J)` (layer cake over `Max`) or
`(e - 2) m (m - 1) ≤ 2 (m Q + J_all)` (layer cake over all of `T`), then Wilf holds. -/
theorem wilf_of_stair_allN (S : NumSgp) (hn : S.embDim = n + 1)
    (hmain : ∀ (σ : Fin n ≃ S.Gen) (St : StairN n), (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) →
      St.T.card = S.mult → St.Tile (fun i => (σ i).1) St.T.card →
      (n - 1) * (St.T.card * (St.T.card - 1)) ≤ 2 * ((St.T.card + 1) * St.Q + St.Jfull) ∨
      (n - 1) * (St.T.card * (St.T.card - 1)) ≤ 2 * (St.T.card * St.Q + St.Jafull)) :
    S.WilfIneq := by
  obtain ⟨σ⟩ := exists_equiv hn
  obtain ⟨St, hSt, hcardT⟩ := exists_stairN σ
  have hT := stairN_tile hSt
  have h := hmain σ St hSt hcardT (by rw [hcardT]; exact hT)
  have hJ := stairN_dst_ge hSt (St.mx.sup St.mu + 1)
  have hJa := stairN_dst_ge_Ja hSt (St.T.sup St.mu + 1)
  rw [hcardT] at h hJ hJa
  refine (wilf_iff_dstN hSt).2 ?_
  rcases h with h | h
  · exact h.trans (Nat.mul_le_mul_left 2 hJ)
  · exact h.trans (Nat.mul_le_mul_left 2 hJa)

/-- **Reduction for `e = 5`, both staircase bounds**: `(SI)` `3 m (m - 1) ≤ 2 ((m + 1) Q + J)`
or `(SI*)` `3 m (m - 1) ≤ 2 (m Q + J_all)` for the staircase of `S` implies Wilf. -/
theorem wilf_of_stair_all5 (S : NumSgp) (he : S.embDim = 5)
    (hmain : ∀ (σ : Fin 4 ≃ S.Gen) (St : Stair4), (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) →
      St.T.card = S.mult → St.Tile (fun i => (σ i).1) St.T.card →
      3 * (St.T.card * (St.T.card - 1)) ≤ 2 * ((St.T.card + 1) * St.Q + St.Jfull) ∨
      3 * (St.T.card * (St.T.card - 1)) ≤ 2 * (St.T.card * St.Q + St.Jafull)) :
    S.WilfIneq :=
  wilf_of_stair_allN S he hmain

/-- **Reduction for `e = 5`, tile form, both bounds**: if every tile `T ⊆ ℕ⁴` of size
`m = S.mult` (modulo `m`, weights `p_l ≥ m + 1`, weights of `T` at most `c + m - 1`) satisfies
`(SI)` or `(SI*)`, then Wilf holds for `S`. -/
theorem wilf_of_tile_all5 (S : NumSgp) (he : S.embDim = 5)
    (hmain : ∀ (St : Stair4) (p : Fin 4 → ℕ), St.T.card = S.mult → St.Tile p St.T.card →
      (∀ l, St.T.card + 1 ≤ p l) → (∀ u ∈ St.T, StairN.wt p u ≤ S.cond + S.mult - 1) →
      3 * (St.T.card * (St.T.card - 1)) ≤ 2 * ((St.T.card + 1) * St.Q + St.Jfull) ∨
      3 * (St.T.card * (St.T.card - 1)) ≤ 2 * (St.T.card * St.Q + St.Jafull)) :
    S.WilfIneq :=
  wilf_of_stair_all5 S he fun σ St hSt hc hT =>
    hmain St _ hc hT (fun l => by rw [hc]; exact S.gen_gt (σ l)) fun _ hu => stairN_wt_le hSt hu

end NumSgp

end Wilf
