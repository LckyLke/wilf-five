module

public import Wilf.Five.Build

@[expose] public section

/-!
# The reduction for `e = 5`: from the staircase inequality to Wilf's inequality

With `m = |T|`, `M = c + m - 1`, `s(t) = M - w(t)`, `Q = ∑_u ∑_l ht(top_l u)` and the layer cake
`J = ∑_{v ≥ 1} C(K_v, 2)` (`StairN.Jfull`; every truncation `StairN.Jr r` is smaller):

* `wilf_iff_dstN` (exact, every `e = n + 1`): Wilf's inequality holds iff
  `(e - 2) m (m - 1) ≤ 2 ∑_u ∑_l s(top_l u)`;
* `wilf_of_stairN` (every `e`): `(e - 2) m (m - 1) ≤ 2 ((m + 1) Q + J)` implies Wilf;
* `wilf_of_stair5` (`e = 5`): the staircase inequality `3 m (m - 1) ≤ 2 ((m + 1) Q + J)`,
  that is `(m + 1) Q + J ≥ (3/2) m (m - 1)`, implies Wilf's inequality.

The key steps: `s(t) ≥ (m + 1) ht(t)` because every generator other than `m` is `≥ m + 1`, and
`s` is injective on `Max`, where each `t ∈ Max` is the top of `t_l + 1` points in direction `l`
(`StairN.dst_ge_J`); the reflection identity `(n + 1) ∑ w + ∑ s(top) = n m M` (`StairN.reflect`)
turns this into the bound for the sum of the Apéry set (`wilf_iff_sum_ap`). This mirrors
`wilf_of_stair` (`Wilf/Nog9.lean`) for `e = 4`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Wilf.NumSgp

/-- The arithmetic of the reduction, for every `n = e - 1`. -/
theorem wilf_arith_iff {n B D c m : ℕ} (hm : 0 < m)
    (hR : (n + 1) * B + D = n * (m * (c + m - 1))) :
    2 * ((n + 1) * B) ≤ 2 * (n * (m * c)) + (n + 1) * (m * (m - 1))
      ↔ (n - 1) * (m * (m - 1)) ≤ 2 * D := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : c + (k + 1) - 1 = c + k := by omega
  rw [e] at hR
  rcases n with _ | a
  · simp only [Nat.zero_add, Nat.zero_mul, Nat.one_mul, Nat.zero_sub, Nat.mul_zero] at hR ⊢
    constructor <;> intro _ <;> omega
  · simp only [Nat.add_sub_cancel]
    constructor
    · intro h; nlinarith [hR, h]
    · intro h; nlinarith [hR, h]

variable {S : NumSgp} {n : ℕ}

/-- **Exact form of Wilf's inequality** on the staircase (every `e = n + 1`):
`c ≤ e |L|` iff `(e - 2) m (m - 1) ≤ 2 ∑_u ∑_l (M - w(top_l u))`, with `M = c + m - 1`. -/
theorem wilf_iff_dstN {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) :
    S.WilfIneq ↔ (n - 1) * (S.mult * (S.mult - 1))
      ≤ 2 * St.Dst (fun i => (σ i).1) (S.cond + S.mult - 1) := by
  have hn := card_gen_eq σ
  have hcardT := stairN_card hSt
  have hM : ∀ u ∈ St.T, StairN.wt (fun i => (σ i).1) u ≤ S.cond + S.mult - 1 :=
    fun u hu => stairN_wt_le hSt hu
  have hR := St.reflect hM
  rw [stairN_sum_wt hSt, hcardT] at hR
  rw [S.wilf_iff_sum_ap, hn, Nat.add_sub_cancel]
  exact wilf_arith_iff S.mult_pos hR

/-- **The staircase bound** for the staircase of a semigroup: with `s(t) = M - w(t)`,
`M = c + m - 1`: `(m + 1) Q + J_r ≤ ∑_u ∑_l s(top_l u)` for every truncation `r`
(and `J_r ≤ J_full` with equality for large `r`, `StairN.Jr_le_Jfull`). -/
theorem stairN_dst_ge {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) (r : ℕ) :
    (St.T.card + 1) * St.Q + St.Jr r ≤ St.Dst (fun i => (σ i).1) (S.cond + S.mult - 1) := by
  have hcardT := stairN_card hSt
  refine St.dst_ge_J (fun i => ?_) (fun u hu => stairN_wt_le hSt hu)
    (fun u hu v hv h => stairN_wt_inj hSt (St.mem_mx.1 hu).1 (St.mem_mx.1 hv).1 h) r
  rw [hcardT]; exact S.gen_gt (σ i)

/-- **Reduction for every `e = n + 1`**: if `(e - 2) m (m - 1) ≤ 2 ((m + 1) Q + J)` for the
staircase of `S`, then Wilf's inequality holds. -/
theorem wilf_of_stairN (S : NumSgp) (hn : S.embDim = n + 1)
    (hmain : ∀ (σ : Fin n ≃ S.Gen) (St : StairN n), (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) →
      St.T.card = S.mult → St.Tile (fun i => (σ i).1) St.T.card →
      (n - 1) * (St.T.card * (St.T.card - 1)) ≤ 2 * ((St.T.card + 1) * St.Q + St.Jfull)) :
    S.WilfIneq := by
  obtain ⟨σ⟩ := exists_equiv hn
  obtain ⟨St, hSt, hcardT⟩ := exists_stairN σ
  have hT := stairN_tile hSt
  have hM : ∀ u ∈ St.T, StairN.wt (fun i => (σ i).1) u ≤ S.cond + S.mult - 1 :=
    fun u hu => stairN_wt_le hSt hu
  have hpm : ∀ i, St.T.card + 1 ≤ (fun i => (σ i).1) i := fun i => by
    rw [hcardT]; exact S.gen_gt (σ i)
  have hinj : ∀ u ∈ St.mx, ∀ v ∈ St.mx,
      StairN.wt (fun i => (σ i).1) u = StairN.wt (fun i => (σ i).1) v → u = v :=
    fun u hu v hv h => stairN_wt_inj hSt (St.mem_mx.1 hu).1 (St.mem_mx.1 hv).1 h
  have hJ := St.dst_ge_J hpm hM hinj (St.mx.sup St.mu + 1)
  have hD := (hmain σ St hSt hcardT (by rw [hcardT]; exact hT)).trans
    (Nat.mul_le_mul_left 2 hJ)
  rw [hcardT] at hD
  exact (wilf_iff_dstN hSt).2 hD

/-- **Reduction for `e = 5`**: the staircase inequality `(m + 1) Q + J ≥ (3/2) m (m - 1)`
(with the full layer cake `J = ∑_{v ≥ 1} C(K_v, 2)`), for the staircase of `S` in `ℕ⁴`,
implies Wilf's inequality. -/
theorem wilf_of_stair5 (S : NumSgp) (he : S.embDim = 5)
    (hmain : ∀ (σ : Fin 4 ≃ S.Gen) (St : Stair4), (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) →
      St.T.card = S.mult → St.Tile (fun i => (σ i).1) St.T.card →
      3 * (St.T.card * (St.T.card - 1)) ≤ 2 * ((St.T.card + 1) * St.Q + St.Jfull)) :
    S.WilfIneq :=
  wilf_of_stairN S he hmain

/-- The same with a truncated layer cake `J_r = ∑_{1 ≤ v < r} C(K_v, 2)` (for example `r = 7`,
`StairN.J`, the range of the `e = 4` files). -/
theorem wilf_of_stair5_Jr (S : NumSgp) (he : S.embDim = 5) (r : ℕ)
    (hmain : ∀ (σ : Fin 4 ≃ S.Gen) (St : Stair4), (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) →
      St.T.card = S.mult → St.Tile (fun i => (σ i).1) St.T.card →
      3 * (St.T.card * (St.T.card - 1)) ≤ 2 * ((St.T.card + 1) * St.Q + St.Jr r)) :
    S.WilfIneq :=
  wilf_of_stair5 S he fun σ St hSt hc hT =>
    (hmain σ St hSt hc hT).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (St.Jr_le_Jfull r) _))

/-- **Reduction for `e = 5`, tile form**: if the staircase inequality holds for every tile
`T ⊆ ℕ⁴` of size `m = S.mult` (modulo `m`, for weights `p_l ≥ m + 1` that bound the
weights of `T` by `M = c + m - 1` and are injective on `T`), then Wilf's inequality holds
for `S`. -/
theorem wilf_of_tile5 (S : NumSgp) (he : S.embDim = 5)
    (hmain : ∀ (St : Stair4) (p : Fin 4 → ℕ), St.T.card = S.mult → St.Tile p St.T.card →
      (∀ l, St.T.card + 1 ≤ p l) → (∀ u ∈ St.T, StairN.wt p u ≤ S.cond + S.mult - 1) →
      3 * (St.T.card * (St.T.card - 1)) ≤ 2 * ((St.T.card + 1) * St.Q + St.Jfull)) :
    S.WilfIneq :=
  wilf_of_stair5 S he fun σ St hSt hc hT =>
    hmain St _ hc hT (fun l => by rw [hc]; exact S.gen_gt (σ l)) fun _ hu => stairN_wt_le hSt hu

end Wilf.NumSgp
