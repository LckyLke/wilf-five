module

public import Wilf.Cases

/-!
# An unconditional weak form of Wilf's inequality (Zhai 2011, arXiv:1111.2779, Theorem 1)

`2c ≤ 2 e |L| + (e - 2)(m - 1)` for **every** numerical semigroup.

Choose for each Apéry element its lexicographically least factorization into primitives `≠ m`.
These exponent vectors form a divisor-closed set `T`. On each axis-parallel line, `T` is an
interval `[0, k]`, and reflection of these intervals gives `e · ∑ w ≤ (e - 1) m (c + m - 1)`.
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- The primitives other than `m`. -/
abbrev Gen := {p // p ∈ S.prims.erase S.mult}

variable {S} in
/-- The value of an exponent vector. -/
noncomputable def val (u : S.Gen → ℕ) : ℕ := ∑ i, u i * i.1

theorem val_add (u v : S.Gen → ℕ) : val (u + v) = val u + val v := by
  simp [val, Nat.add_mul, sum_add_distrib]

theorem gen_prim (i : S.Gen) : S.IsPrim i.1 := S.mem_prims.1 (mem_of_mem_erase i.2)

theorem val_mem (u : S.Gen → ℕ) : val u ∈ S := by
  have : val u ∈ S.carrier := S.carrier.sum_mem fun i _ => by
    have := S.carrier.nsmul_mem (S.gen_prim i).1 (u i)
    rwa [smul_eq_mul] at this
  exact this

theorem val_update [DecidableEq S.Gen] (u : S.Gen → ℕ) (i : S.Gen) (k : ℕ) :
    val (Function.update u i k) + u i * i.1 = val u + k * i.1 := by
  unfold val
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (a := i) _ (fun j => u j * j.1) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, Function.update u i k j * j.1 = ∑ j ∈ univ.erase i, u j * j.1 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  omega

theorem exists_fac {w : ℕ} (hw : S.IsAp w) : ∃ u : S.Gen → ℕ, val u = w := by
  classical
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases h0 : w = 0
    · exact ⟨0, by simp [val, h0]⟩
    · obtain ⟨p, y, hp, hy, hpy⟩ := S.exists_prim_add hw.1 h0
      subst hpy
      have hpm : p ≠ S.mult := (hw.of_add hp.1 hy).ne_mult
      have hyap : S.IsAp y := (Nat.add_comm p y ▸ hw).of_add hy hp.1
      have := hp.2.1
      obtain ⟨u, hu⟩ := ih y (by omega) hyap
      let i : S.Gen := ⟨p, by simp [hpm, hp]⟩
      refine ⟨Function.update u i (u i + 1), ?_⟩
      have h := S.val_update u i (u i + 1)
      have hi : i.1 = p := rfl
      rw [Nat.add_mul, hi] at h
      omega

/-- Canonical (lexicographically least) factorizations of Apéry elements. -/
def Can (u : S.Gen → ℕ) : Prop :=
  S.IsAp (val u) ∧ ∀ v : S.Gen → ℕ, val v = val u → toLex u ≤ toLex v

theorem exists_can {w : ℕ} (hw : S.IsAp w) : ∃ u, S.Can u ∧ val u = w := by
  obtain ⟨u₀, hu₀⟩ := S.exists_fac hw
  obtain ⟨u, hu, hmin⟩ := (wellFounded_lt (α := Lex (S.Gen → ℕ))).has_min
    {l | val (ofLex l) = w} ⟨toLex u₀, hu₀⟩
  refine ⟨ofLex u, ⟨?_, fun v hv => ?_⟩, hu⟩
  · have : val (ofLex u) = w := hu
    rw [this]; exact hw
  · exact not_lt.1 (hmin (toLex v) (hv.trans hu))

variable {S} in
theorem Can.inj {u v : S.Gen → ℕ} (hu : S.Can u) (hv : S.Can v) (h : val u = val v) : u = v :=
  toLex.injective (le_antisymm (hu.2 v h.symm) (hv.2 u h))

variable {S} in
/-- Canonical factorizations are closed under divisors. -/
theorem Can.down {u v : S.Gen → ℕ} (hu : S.Can u) (hvu : v ≤ u) : S.Can v := by
  have hsplit : v + (u - v) = u := add_tsub_cancel_of_le hvu
  have hval := S.val_add v (u - v)
  rw [hsplit] at hval
  refine ⟨?_, fun v' hv' => ?_⟩
  · have := hu.1
    rw [hval] at this
    exact this.of_add (S.val_mem v) (S.val_mem _)
  · have h1 : val (v' + (u - v)) = val u := by rw [S.val_add, hv', hval]
    have h2 := hu.2 _ h1
    rw [← hsplit, toLex_add, add_tsub_cancel_left, toLex_add] at h2
    exact le_of_add_le_add_right h2

/-- A finite set that contains exactly the canonical factorizations, with sums over it. -/
theorem exists_T : ∃ T : Finset (S.Gen → ℕ), (∀ u, u ∈ T ↔ S.Can u) ∧ T.card = S.mult ∧
    ∑ u ∈ T, val u = ∑ w ∈ S.ap, w := by
  classical
  choose! φ hφ using fun w (hw : S.IsAp w) => S.exists_can hw
  have hinj : Set.InjOn φ S.ap := fun w hw v hv h => by
    have h1 := (hφ w (S.mem_ap.1 hw)).2
    have h2 := (hφ v (S.mem_ap.1 hv)).2
    rw [← h1, ← h2, h]
  refine ⟨S.ap.image φ, fun u => ?_, ?_, ?_⟩
  · simp only [mem_image, mem_ap]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hφ w hw).1
    · intro hu
      exact ⟨val u, hu.1, (hφ _ hu.1).1.inj hu (hφ _ hu.1).2⟩
  · rw [card_image_of_injOn hinj, S.card_ap]
  · rw [sum_image hinj]
    exact sum_congr rfl fun w hw => (hφ w (S.mem_ap.1 hw)).2

/-- The exact height formula `m d(x) + x = c + (x + ρ) mod m` for Apéry elements. -/
theorem d_formula {x : ℕ} (hx : S.IsAp x) :
    S.d x * S.mult + x = S.cond + (x + S.rho) % S.mult := by
  have hm := S.mult_pos
  have hq := S.q_mul
  obtain ⟨h1, h2⟩ := S.d_spec x
  have hlt := IsAp.lt S hx
  have hdz : S.cond ≤ x → S.d x * S.mult = 0 := fun h => by rw [S.d_eq_zero h, Nat.zero_mul]
  have hge : S.q * S.mult ≤ x + S.rho + S.d x * S.mult := by omega
  have e1 : (x + S.rho + S.d x * S.mult - S.q * S.mult) % S.mult = (x + S.rho) % S.mult := by
    have a1 : (x + S.rho + S.d x * S.mult - S.q * S.mult + S.q * S.mult) % S.mult
        = (x + S.rho + S.d x * S.mult) % S.mult := by rw [Nat.sub_add_cancel hge]
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at a1
    exact a1
  rw [← e1, Nat.mod_eq_of_lt (by
    rcases Nat.lt_or_ge x S.cond with h | h
    · omega
    · have := hdz h; omega)]
  omega

theorem sum_residues : 2 * ∑ x ∈ S.ap, (x + S.rho) % S.mult = S.mult * (S.mult - 1) := by
  classical
  have hm := S.mult_pos
  have himg : S.ap.image (fun x => (x + S.rho) % S.mult) = range S.mult := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, -, rfl⟩ := mem_image.1 hy
      exact mem_range.2 (Nat.mod_lt _ hm)
    · rw [card_image_of_injOn, card_range, S.card_ap]
      intro x hx y hy h
      exact IsAp.inj (S.mem_ap.1 hx) (S.mem_ap.1 hy) (Nat.ModEq.add_right_cancel' S.rho h)
  have hinj : Set.InjOn (fun x => (x + S.rho) % S.mult) S.ap := fun x hx y hy h =>
    IsAp.inj (S.mem_ap.1 hx) (S.mem_ap.1 hy) (Nat.ModEq.add_right_cancel' S.rho h)
  rw [← sum_image (f := fun y => y) hinj, himg, Nat.mul_comm, sum_range_id_mul_two]

end Wilf.NumSgp
