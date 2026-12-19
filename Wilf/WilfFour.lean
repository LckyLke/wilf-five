module

public import Wilf.StairLabel
public import Wilf.StairRed

/-!
# The staircase of a numerical semigroup of embedding dimension 4
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf

namespace NumSgp

variable (S : NumSgp)

theorem can_zero : S.Can 0 := by
  obtain ⟨r, hr, hrv⟩ := S.exists_can S.isAp_zero
  have : r = 0 := by
    funext i
    have h1 : r i * i.1 ≤ val r := single_le_sum (f := fun j : S.Gen => r j * j.1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hrv] at h1
    have h2 := S.gen_pos i
    have h3 : r i * 1 ≤ r i * i.1 := Nat.mul_le_mul_left _ h2
    simp only [Pi.zero_apply]
    omega
  rwa [this] at hr

theorem can_coord_lt {u : S.Gen → ℕ} (hu : S.Can u) (i : S.Gen) : u i < S.cond + S.mult := by
  have h1 : u i * i.1 ≤ val u := single_le_sum (f := fun j : S.Gen => u j * j.1)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 := S.gen_pos i
  have h3 : u i * 1 ≤ u i * i.1 := Nat.mul_le_mul_left _ h2
  have h4 := IsAp.lt S hu.1
  omega

theorem gen_gt (i : S.Gen) : S.mult + 1 ≤ i.1 := by
  have hp := S.gen_prim i
  have h1 := mult_le hp.1 hp.2.1
  have h2 := ne_of_mem_erase i.2
  omega

variable {S}

/-- Reindexing of exponent vectors by `Fin 3`. -/
def up (σ : Fin 3 ≃ S.Gen) (v : V) : S.Gen → ℕ := fun x => v (σ.symm x)

theorem up_le {σ : Fin 3 ≃ S.Gen} {u v : V} (h : u ≤ v) : up σ u ≤ up σ v := fun x => h (σ.symm x)

theorem up_update (σ : Fin 3 ≃ S.Gen) (v : V) (i : Fin 3) (a : ℕ) [DecidableEq S.Gen] :
    up σ (Function.update v i a) = Function.update (up σ v) (σ i) a := by
  funext x
  by_cases hx : x = σ i
  · subst hx
    rw [Function.update_self]
    unfold up
    rw [Equiv.symm_apply_apply, Function.update_self]
  · rw [Function.update_of_ne hx]
    unfold up
    rw [Function.update_of_ne fun hh => hx (by rw [← hh, Equiv.apply_symm_apply])]

theorem val_up (σ : Fin 3 ≃ S.Gen) (v : V) : val (up σ v) = Stair.wt (fun i => (σ i).1) v := by
  unfold val up Stair.wt
  refine (Equiv.sum_comp σ (fun x : S.Gen => v (σ.symm x) * x.1)).symm.trans ?_
  exact sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]

open Classical in
/-- The staircase of a numerical semigroup with `e = 4`. -/
theorem exists_stair (σ : Fin 3 ≃ S.Gen) : ∃ St : Stair, ∀ v, v ∈ St.T ↔ S.Can (up σ v) := by
  obtain ⟨T, hT, -, -⟩ := S.exists_T
  have hbij : Function.Injective fun (u : S.Gen → ℕ) => (fun i => u (σ i) : V) := by
    intro u w h
    funext x
    have := congrFun h (σ.symm x)
    simpa using this
  have hupdown : ∀ u : S.Gen → ℕ, up σ (fun i => u (σ i)) = u := fun u => by
    funext x; show u (σ (σ.symm x)) = u x; rw [Equiv.apply_symm_apply]
  have hmem : ∀ v : V, v ∈ T.image (fun u => (fun i => u (σ i) : V)) ↔ S.Can (up σ v) := by
    intro v
    rw [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hupdown]; exact (hT u).1 hu
    · intro hv
      refine ⟨up σ v, (hT _).2 hv, ?_⟩
      funext i; unfold up; rw [Equiv.symm_apply_apply]
  have hzero : up σ (0 : V) = 0 := rfl
  -- the full-support minimal non-member, or a vector with large coordinates
  obtain ⟨g, gpos, gnot, hstar⟩ : ∃ g : V, (∀ i, 1 ≤ g i) ∧ ¬ S.Can (up σ g) ∧
      ∀ u : V, (∀ i, S.Can (up σ (Function.update u i 0))) → ¬ g ≤ u → S.Can (up σ u) := by
    have key : ∀ u : V, (∀ i, S.Can (up σ (Function.update u i 0))) → ¬ S.Can (up σ u) →
        ∃ h, h ≤ up σ u ∧ S.MinNon h ∧ ∀ x, h x ≠ 0 := by
      intro u hu hn
      obtain ⟨h, hle, hmin⟩ := S.exists_minNon _ hn
      refine ⟨h, hle, hmin, fun x hx => hmin.1 ?_⟩
      refine (hu (σ.symm x)).down fun y => ?_
      rw [up_update, Equiv.apply_symm_apply]
      by_cases hyx : y = x
      · subst hyx; rw [Function.update_self, hx]
      · rw [Function.update_of_ne hyx]; exact hle y
    by_cases hex : ∃ h, S.MinNon h ∧ ∀ x, h x ≠ 0
    · obtain ⟨h, hmin, hfull⟩ := hex
      refine ⟨fun i => h (σ i), fun i => Nat.one_le_iff_ne_zero.2 (hfull _), ?_, ?_⟩
      · rw [hupdown]; exact hmin.1
      · intro u hu hg
        by_contra hn
        obtain ⟨h', hle, hmin', hfull'⟩ := key u hu hn
        have : Nonempty S.Gen := ⟨σ 0⟩
        have e := hmin.full_unique hmin' hfull hfull'
        subst e
        apply hg
        intro i
        have := hle (σ i)
        unfold up at this
        rwa [Equiv.symm_apply_apply] at this
    · refine ⟨fun _ => S.cond + S.mult + 1, fun _ => Nat.le_add_left _ _, fun hc => ?_, ?_⟩
      · have h1 : S.cond + S.mult + 1 < S.cond + S.mult := S.can_coord_lt hc (σ 0)
        omega
      · intro u hu _
        by_contra hn
        obtain ⟨h', -, hmin', hfull'⟩ := key u hu hn
        exact hex ⟨h', hmin', hfull'⟩
  refine ⟨⟨T.image (fun u => (fun i => u (σ i) : V)), ?_, ?_, g, gpos, ?_, ?_⟩, hmem⟩
  · rw [hmem, hzero]; exact S.can_zero
  · intro u v hu hv
    rw [hmem] at hu ⊢
    exact hu.down (up_le hv)
  · rw [hmem]; exact gnot
  · intro u hu hg
    rw [hmem]
    exact hstar u (fun i => (hmem _).1 (hu i)) hg

end NumSgp

end Wilf
