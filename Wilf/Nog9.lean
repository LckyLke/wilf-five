module

public import Wilf.Nog8
public import Wilf.WilfFour

/-!
# Wilf's inequality for `e = 4`, tiles without a full-support minimal non-member
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable {S : NumSgp}

open Classical in
/-- A generator is its own canonical vector. -/
theorem can_single (x : S.Gen) : S.Can (Function.update (0 : S.Gen → ℕ) x 1) := by
  have hp := S.gen_prim x
  have hne : x.1 ≠ S.mult := ne_of_mem_erase x.2
  obtain ⟨u, hu, huv⟩ := S.exists_can (hp.isAp S hne)
  have hu0 : ∃ y, u y ≠ 0 := by
    by_contra h
    push Not at h
    have : val u = 0 := sum_eq_zero fun y _ => by rw [h y, Nat.zero_mul]
    have := S.gen_pos x
    omega
  obtain ⟨y, hy⟩ := hu0
  have hle : Function.update (0 : S.Gen → ℕ) y 1 ≤ u := fun z => by
    by_cases hz : z = y
    · subst hz; rw [Function.update_self]; exact Nat.one_le_iff_ne_zero.2 hy
    · rw [Function.update_of_ne hz]; exact Nat.zero_le _
  have hc := hu.down hle
  have hval := S.val_pred hy
  have hyx : y = x := by
    by_contra hne'
    have h1 : val (S.pred u y) ≠ 0 := by
      intro h0
      apply hne'
      apply Subtype.ext
      omega
    have h2 := S.gen_pos y
    rcases hp.2.2 _ _ (S.val_mem (S.pred u y)) (S.gen_prim y).1 (by omega) with h | h
    · exact h1 h
    · omega
  rw [← hyx]; exact hc

/-- From a bound for the distances of the line ends to Wilf's inequality (`e = 4`). -/
theorem wilf_of_stair (S : NumSgp) (he : S.embDim = 4)
    (hmain : ∀ (σ : Fin 3 ≃ S.Gen) (St : Stair), (∀ v, v ∈ St.T ↔ S.Can (up σ v)) →
      St.T.card = S.mult → St.T.card * (St.T.card - 1) ≤ (St.T.card + 1) * St.Qh + St.J) :
    S.WilfIneq := by
  classical
  have hcard : Fintype.card S.Gen = 3 := by
    rw [Fintype.card_coe, S.card_prims_erase, he]
  let σ : Fin 3 ≃ S.Gen := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨St, hSt⟩ := exists_stair (S := S) σ
  obtain ⟨T, hT, hTcard, hTsum⟩ := S.exists_T
  have hupdown : ∀ u : S.Gen → ℕ, up σ (fun i => u (σ i)) = u := fun u => by
    funext x; show u (σ (σ.symm x)) = u x; rw [Equiv.apply_symm_apply]
  have hdownup : ∀ v : V, (fun i => up σ v (σ i)) = v := fun v => by
    funext i; unfold up; rw [Equiv.symm_apply_apply]
  have hcardT : St.T.card = S.mult := by
    rw [← hTcard]
    refine card_nbij' (fun v => up σ v) (fun u => fun i => u (σ i)) ?_ ?_ ?_ ?_
    · intro v hv
      exact mem_coe.2 ((hT _).2 ((hSt v).1 (mem_coe.1 hv)))
    · intro u hu
      refine mem_coe.2 ((hSt _).2 ?_)
      rw [hupdown]
      exact (hT u).1 (mem_coe.1 hu)
    · intro v _
      exact hdownup v
    · intro u _
      exact hupdown u
  set p : Fin 3 → ℕ := fun i => (σ i).1 with hp
  have hsum : ∑ v ∈ St.T, Stair.wt p v = ∑ w ∈ S.ap, w := by
    rw [← hTsum]
    refine sum_nbij' (fun v => up σ v) (fun u => fun i => u (σ i)) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      exact (hT _).2 ((hSt v).1 hv)
    · intro u hu
      rw [hSt, hupdown]
      exact (hT u).1 hu
    · intro v _
      exact hdownup v
    · intro u _
      exact hupdown u
    · intro v _
      exact (val_up σ v).symm
  have hM : ∀ u ∈ St.T, Stair.wt p u ≤ S.cond + S.mult - 1 := fun u hu => by
    have h1 := IsAp.lt S ((hSt u).1 hu).1
    rw [val_up] at h1
    show Stair.wt (fun i => (σ i).1) u ≤ _
    omega
  have hpm : ∀ i, St.T.card + 1 ≤ p i := fun i => by
    rw [hcardT]; exact S.gen_gt (σ i)
  have hinj : ∀ u ∈ St.mx, ∀ v ∈ St.mx, Stair.wt p u = Stair.wt p v → u = v := by
    intro u hu v hv he
    have h1 := (hSt u).1 (St.mem_mx.1 hu).1
    have h2 := (hSt v).1 (St.mem_mx.1 hv).1
    have h3 : up σ u = up σ v := h1.inj h2 (by rw [val_up, val_up]; exact he)
    rw [← hdownup u, ← hdownup v, h3]
  have hD := (hmain σ St hSt hcardT).trans (St.dst_ge_J hpm hM hinj)
  have hR := Stair.reflect hM
  rw [hcardT] at hD hR
  rw [hsum] at hR
  rw [S.wilf_iff_sum_ap, he]
  obtain ⟨n, hn⟩ : ∃ n, S.mult = n + 1 := ⟨S.mult - 1, by have := S.mult_pos; omega⟩
  rw [hn] at hD hR ⊢
  simp only [Nat.add_sub_cancel] at hD ⊢
  have e : S.cond + (n + 1) - 1 = S.cond + n := by omega
  rw [e] at hR hD
  generalize ∑ w ∈ S.ap, w = B at *
  generalize St.Dst p (S.cond + n) = D at *
  generalize S.cond = c at *
  nlinarith

/-- All axes of the staircase have at least two points. -/
theorem stair_ax {σ : Fin 3 ≃ S.Gen} {St : Stair} (hSt : ∀ v, v ∈ St.T ↔ S.Can (up σ v))
    (l : Fin 3) : 2 ≤ St.ax l := by
  classical
  have h1 : Stair.av l 1 ∈ St.T := by
    rw [hSt]
    have e : up σ (Stair.av l 1) = Function.update (0 : S.Gen → ℕ) (σ l) 1 := by
      funext x
      unfold up Stair.av pt
      by_cases hx : x = σ l
      · subst hx; rw [Function.update_self, Equiv.symm_apply_apply]; simp
      · rw [Function.update_of_ne hx]
        have : σ.symm x ≠ l := fun hh => hx (by rw [← hh, Equiv.apply_symm_apply])
        simp [this]
    rw [e]
    exact can_single (σ l)
  have := Stair.av_mem.1 h1
  omega

end Wilf.NumSgp
