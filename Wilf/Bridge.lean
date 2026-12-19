module

public import Wilf.Weak

/-!
# Wilf's inequality as a bound on the sum of the Apéry set
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- Each element of `L` lies in exactly one column, so `|L| = ∑ d`. -/
theorem left_card_eq : S.left.card = ∑ x ∈ S.ap, S.d x := by
  classical
  refine le_antisymm ?_ S.sum_d_le
  choose! w t hw ht using fun n (hn : n ∈ S) => S.exists_ap hn
  have h := card_le_card_of_injOn (s := S.left) (t := S.ap.sigma fun x => range (S.d x))
    (fun n => (⟨w n, t n⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
  · simpa [card_sigma] using h
  · intro n hn
    have hn' := S.mem_left.1 (mem_coe.1 hn)
    have h1 := ht n hn'.2
    have h2 := S.d_spec (w n)
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_ap, mem_range]
    refine ⟨hw n hn'.2, ?_⟩
    by_contra hcon
    have h3 : S.d (w n) * S.mult ≤ t n * S.mult := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro a ha b hb hab
    simp only [Sigma.mk.injEq, heq_eq_eq] at hab
    have ha' := ht a (S.mem_left.1 (mem_coe.1 ha)).2
    have hb' := ht b (S.mem_left.1 (mem_coe.1 hb)).2
    rw [ha', hb', hab.1, hab.2]

/-- Selmer's formula in the form `2 m |L| + 2 ∑ w = 2 m c + m (m - 1)`. -/
theorem selmer : 2 * (S.mult * S.left.card) + 2 * ∑ x ∈ S.ap, x
    = 2 * (S.mult * S.cond) + S.mult * (S.mult - 1) := by
  have h2 := S.sum_residues
  have h4 : S.mult * ∑ x ∈ S.ap, S.d x + ∑ x ∈ S.ap, x
      = S.mult * S.cond + ∑ x ∈ S.ap, (x + S.rho) % S.mult := by
    rw [mul_sum, ← sum_add_distrib]
    rw [sum_congr rfl fun x hx => by rw [Nat.mul_comm, S.d_formula (S.mem_ap.1 hx)]]
    rw [sum_add_distrib, sum_const, S.card_ap, smul_eq_mul]
  rw [S.left_card_eq]
  omega

/-- Wilf's inequality as a bound on the Apéry set:
`2 e ∑ w ≤ 2 (e - 1) m c + e m (m - 1)`. -/
theorem wilf_iff_sum_ap : S.WilfIneq ↔
    2 * (S.embDim * ∑ x ∈ S.ap, x)
      ≤ 2 * ((S.embDim - 1) * (S.mult * S.cond)) + S.embDim * (S.mult * (S.mult - 1)) := by
  have hm := S.mult_pos
  have hs := S.selmer
  obtain ⟨n, hn⟩ : ∃ n, S.embDim = n + 1 := ⟨S.embDim - 1, by have := S.embDim_pos; omega⟩
  unfold WilfIneq
  rw [hn]
  simp only [Nat.add_sub_cancel]
  generalize S.left.card = L at *
  generalize ∑ x ∈ S.ap, x = B at *
  generalize S.mult * (S.mult - 1) = Y at *
  generalize S.cond = c at *
  have key : (n + 1) * (2 * (S.mult * L) + 2 * B) = (n + 1) * (2 * (S.mult * c) + Y) := by rw [hs]
  constructor
  · intro h
    have h1 : S.mult * c ≤ S.mult * ((n + 1) * L) := Nat.mul_le_mul_left _ h
    nlinarith
  · intro h
    refine Nat.le_of_mul_le_mul_left ?_ hm
    nlinarith

end Wilf.NumSgp
