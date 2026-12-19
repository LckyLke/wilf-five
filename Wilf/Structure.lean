module

public import Wilf.ThreeE

/-!
# The structure of minimal non-canonical exponent vectors

Known: Hellus-Rechenauer-Waldi, arXiv:1804.06141, Proposition 2.6 (a) and (b).

`Can` is a divisor-closed set of exponent vectors, one for each class modulo `m`. A minimal
non-member `g` and the canonical vector `r` of its class have disjoint supports. So at most one
minimal non-member has full support.
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- `g` with one copy of the generator `i` removed. -/
noncomputable def pred [DecidableEq S.Gen] (g : S.Gen → ℕ) (i : S.Gen) : S.Gen → ℕ :=
  Function.update g i (g i - 1)

open Classical in
/-- A minimal non-member of the set of canonical factorizations. -/
def MinNon (g : S.Gen → ℕ) : Prop := ¬ S.Can g ∧ ∀ i, g i ≠ 0 → S.Can (S.pred g i)

open Classical in
theorem val_pred {g : S.Gen → ℕ} {i : S.Gen} (hi : g i ≠ 0) :
    val (S.pred g i) + i.1 = val g := by
  have h := S.val_update g i (g i - 1)
  unfold pred
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [hk, Nat.succ_sub_one, Nat.succ_mul] at h
  rw [hk, Nat.succ_sub_one]
  omega

open Classical in
theorem pred_inj {g r : S.Gen → ℕ} {i : S.Gen} (hg : g i ≠ 0) (hr : r i ≠ 0)
    (h : S.pred g i = S.pred r i) : g = r := by
  funext j
  have hj := congrFun h j
  unfold pred at hj
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self, Function.update_self] at hj
    omega
  · rwa [Function.update_of_ne hji, Function.update_of_ne hji] at hj

/-- Canonical vectors with congruent values are equal. -/
theorem Can.eq_of_mod {S : NumSgp} {u v : S.Gen → ℕ} (hu : S.Can u) (hv : S.Can v)
    (h : val u % S.mult = val v % S.mult) : u = v :=
  hu.inj hv (IsAp.inj hu.1 hv.1 h)

/-- **Disjoint supports**: a minimal non-member and the canonical vector of its class have no
generator in common. -/
theorem MinNon.disjoint {S : NumSgp} {g r : S.Gen → ℕ} (hg : S.MinNon g) (hr : S.Can r)
    (h : val g % S.mult = val r % S.mult) (i : S.Gen) : g i = 0 ∨ r i = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hgi, hri⟩ := hcon
  have h1 := hg.2 i hgi
  have h2 : S.Can (S.pred r i) := hr.down fun j => by
    unfold pred
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
  have v1 := S.val_pred hgi
  have v2 := S.val_pred hri
  have hmod : val (S.pred g i) % S.mult = val (S.pred r i) % S.mult := by
    have : (val (S.pred g i) + i.1) % S.mult = (val (S.pred r i) + i.1) % S.mult := by
      rw [v1, v2, h]
    exact Nat.ModEq.add_right_cancel' i.1 this
  have heq := h1.eq_of_mod h2 hmod
  exact hg.1 (S.pred_inj hgi hri heq ▸ hr)

/-- Each class modulo `m` has a canonical vector. -/
theorem exists_can_mod (g : S.Gen → ℕ) : ∃ r, S.Can r ∧ val g % S.mult = val r % S.mult := by
  obtain ⟨w, t, hw, ht⟩ := S.exists_ap (S.val_mem g)
  obtain ⟨r, hr, hrw⟩ := S.exists_can hw
  exact ⟨r, hr, by rw [ht, hrw, Nat.add_mul_mod_self_right]⟩

/-- A minimal non-member with full support has value divisible by `m`. -/
theorem MinNon.dvd_of_full {S : NumSgp} {g : S.Gen → ℕ} (hg : S.MinNon g) (hfull : ∀ i, g i ≠ 0) :
    S.mult ∣ val g := by
  obtain ⟨r, hr, hmod⟩ := S.exists_can_mod g
  have hr0 : r = 0 := by
    funext i
    rcases hg.disjoint hr hmod i with h | h
    · exact absurd h (hfull i)
    · exact h
  subst hr0
  have : val (0 : S.Gen → ℕ) = 0 := by simp [val]
  rw [this, Nat.zero_mod] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod

/-- **At most one minimal non-member has full support.** -/
theorem MinNon.full_unique {S : NumSgp} [Nonempty S.Gen] {g h : S.Gen → ℕ} (hg : S.MinNon g)
    (hh : S.MinNon h) (hgf : ∀ i, g i ≠ 0) (hhf : ∀ i, h i ≠ 0) : g = h := by
  classical
  obtain ⟨i⟩ := ‹Nonempty S.Gen›
  have v1 := S.val_pred (hgf i)
  have v2 := S.val_pred (hhf i)
  have hmod : val (S.pred g i) % S.mult = val (S.pred h i) % S.mult := by
    have : (val (S.pred g i) + i.1) % S.mult = (val (S.pred h i) + i.1) % S.mult := by
      rw [v1, v2, Nat.mod_eq_zero_of_dvd (hg.dvd_of_full hgf),
        Nat.mod_eq_zero_of_dvd (hh.dvd_of_full hhf)]
    exact Nat.ModEq.add_right_cancel' i.1 this
  exact S.pred_inj (hgf i) (hhf i) ((hg.2 i (hgf i)).eq_of_mod (hh.2 i (hhf i)) hmod)

end Wilf.NumSgp
