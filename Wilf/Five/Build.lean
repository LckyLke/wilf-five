module

public import Wilf.Five.Stair

@[expose] public section

/-!
# The staircase of a numerical semigroup (`e = 5`: `n = 4`)

For an equivalence `σ : Fin n ≃ S.Gen` (the generators other than `m`), the canonical exponent
vectors, written in the coordinates `σ`, form a staircase `St` in `ℕⁿ` with `|T| = m`; it is a
tile for the weights `p_i = σ i` modulo `m`. This mirrors `exists_stair` (`Wilf/WilfFour.lean`)
and `stair_tile` (`Wilf/Tile.lean`) for `e = 4`; the minimal non-member `g` of the `e = 4`
structure is not part of `StairN` (see `Wilf/Five/Struct.lean` for the structure facts).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Wilf.NumSgp

variable {S : NumSgp} {n : ℕ}

/-- Reindexing of exponent vectors by `Fin n`. -/
def upN (σ : Fin n ≃ S.Gen) (v : VN n) : S.Gen → ℕ := fun x => v (σ.symm x)

/-- The coordinates of an exponent vector in the order `σ`. -/
def dnN (σ : Fin n ≃ S.Gen) (u : S.Gen → ℕ) : VN n := fun i => u (σ i)

@[simp] theorem upN_dnN (σ : Fin n ≃ S.Gen) (u : S.Gen → ℕ) : upN σ (dnN σ u) = u := by
  funext x; simp [upN, dnN]

@[simp] theorem dnN_upN (σ : Fin n ≃ S.Gen) (v : VN n) : dnN σ (upN σ v) = v := by
  funext i; simp [upN, dnN]

theorem upN_apply (σ : Fin n ≃ S.Gen) (v : VN n) (i : Fin n) : upN σ v (σ i) = v i := by
  simp [upN]

theorem upN_le {σ : Fin n ≃ S.Gen} {u v : VN n} (h : u ≤ v) : upN σ u ≤ upN σ v :=
  fun x => h (σ.symm x)

theorem upN_zero (σ : Fin n ≃ S.Gen) : upN σ (0 : VN n) = 0 := rfl

theorem upN_update (σ : Fin n ≃ S.Gen) (v : VN n) (i : Fin n) (a : ℕ) [DecidableEq S.Gen] :
    upN σ (Function.update v i a) = Function.update (upN σ v) (σ i) a := by
  funext x
  by_cases hx : x = σ i
  · subst hx
    rw [Function.update_self]
    unfold upN
    rw [Equiv.symm_apply_apply, Function.update_self]
  · rw [Function.update_of_ne hx]
    unfold upN
    rw [Function.update_of_ne fun hh => hx (by rw [← hh, Equiv.apply_symm_apply])]

theorem val_upN (σ : Fin n ≃ S.Gen) (v : VN n) :
    val (upN σ v) = StairN.wt (fun i => (σ i).1) v := by
  unfold val upN StairN.wt
  refine (Equiv.sum_comp σ (fun x : S.Gen => v (σ.symm x) * x.1)).symm.trans ?_
  exact sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]

/-- An equivalence `Fin n ≃ S.Gen` exists iff `e = n + 1`. -/
theorem card_gen_eq (σ : Fin n ≃ S.Gen) : S.embDim = n + 1 := by
  have h1 := Fintype.card_congr σ
  rw [Fintype.card_fin, Fintype.card_coe, S.card_prims_erase] at h1
  have := S.embDim_pos
  omega

/-- The generators other than `m` of a semigroup with `e = n + 1`, numbered by `Fin n`. -/
theorem exists_equiv (hn : S.embDim = n + 1) : Nonempty (Fin n ≃ S.Gen) := by
  have hcard : Fintype.card S.Gen = n := by
    rw [Fintype.card_coe, S.card_prims_erase, hn, Nat.add_sub_cancel]
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩

/-- **The staircase of a numerical semigroup** in the coordinates `σ`: `T` is the set of
canonical exponent vectors and `|T| = m`. -/
theorem exists_stairN (σ : Fin n ≃ S.Gen) :
    ∃ St : StairN n, (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) ∧ St.T.card = S.mult := by
  classical
  obtain ⟨T, hT, hTcard, -⟩ := S.exists_T
  have hmem : ∀ v : VN n, v ∈ T.image (dnN σ) ↔ S.Can (upN σ v) := by
    intro v
    rw [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [upN_dnN]; exact (hT u).1 hu
    · intro hv
      exact ⟨upN σ v, (hT _).2 hv, dnN_upN σ v⟩
  have hinj : Function.Injective (dnN σ) := fun u w h => by
    rw [← upN_dnN σ u, ← upN_dnN σ w, h]
  refine ⟨⟨T.image (dnN σ), ?_, ?_, ?_⟩, hmem, ?_⟩
  · rw [hmem, upN_zero]; exact S.can_zero
  · intro u v hu hv
    rw [hmem] at hu ⊢
    exact hu.down (upN_le hv)
  · intro l
    rw [hmem, upN_update, upN_zero]
    exact can_single (σ l)
  · rw [card_image_of_injective _ hinj, hTcard]

/-- The staircase of a semigroup has `m` points. -/
theorem stairN_card {σ : Fin n ≃ S.Gen} {St : StairN n} (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) :
    St.T.card = S.mult := by
  obtain ⟨T, hT, hTcard, -⟩ := S.exists_T
  rw [← hTcard]
  refine card_nbij' (upN σ) (dnN σ) ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_coe.2 ((hT _).2 ((hSt v).1 (mem_coe.1 hv)))
  · intro u hu
    refine mem_coe.2 ((hSt _).2 ?_)
    rw [upN_dnN]
    exact (hT u).1 (mem_coe.1 hu)
  · intro v _
    exact dnN_upN σ v
  · intro u _
    exact upN_dnN σ u

/-- The staircase of a numerical semigroup is a tile modulo `m` for the weights `p_i = σ i`. -/
theorem stairN_tile {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) : St.Tile (fun i => (σ i).1) S.mult where
  inj := fun u hu v hv h => by
    have e := ((hSt u).1 hu).eq_of_mod ((hSt v).1 hv) (by rw [val_upN, val_upN]; exact h)
    rw [← dnN_upN σ u, ← dnN_upN σ v, e]
  rep := fun u => by
    obtain ⟨r, hr, hrm⟩ := S.exists_can_mod (upN σ u)
    refine ⟨dnN σ r, ?_, ?_⟩
    · rw [hSt, upN_dnN]; exact hr
    · rw [← val_upN, ← val_upN, upN_dnN, hrm]

/-- The weights of the staircase are at most `M = c + m - 1`. -/
theorem stairN_wt_le {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) {u : VN n} (hu : u ∈ St.T) :
    StairN.wt (fun i => (σ i).1) u ≤ S.cond + S.mult - 1 := by
  have h1 := IsAp.lt S ((hSt u).1 hu).1
  rw [val_upN] at h1
  omega

/-- The weight is injective on the staircase. -/
theorem stairN_wt_inj {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) {u v : VN n} (hu : u ∈ St.T) (hv : v ∈ St.T)
    (h : StairN.wt (fun i => (σ i).1) u = StairN.wt (fun i => (σ i).1) v) : u = v := by
  have e : upN σ u = upN σ v :=
    ((hSt u).1 hu).inj ((hSt v).1 hv) (by rw [val_upN, val_upN]; exact h)
  rw [← dnN_upN σ u, ← dnN_upN σ v, e]

/-- The weights of the staircase add up to the sum of the Apéry set. -/
theorem stairN_sum_wt {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) :
    ∑ v ∈ St.T, StairN.wt (fun i => (σ i).1) v = ∑ w ∈ S.ap, w := by
  obtain ⟨T, hT, -, hTsum⟩ := S.exists_T
  rw [← hTsum]
  refine sum_nbij' (upN σ) (dnN σ) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact (hT _).2 ((hSt v).1 hv)
  · intro u hu
    rw [hSt, upN_dnN]
    exact (hT u).1 hu
  · intro v _
    exact dnN_upN σ v
  · intro u _
    exact upN_dnN σ u
  · intro v _
    exact (val_upN σ v).symm

/-- All weights (generators other than `m`) are at least `m + 1`. -/
theorem stairN_wt_gt (σ : Fin n ≃ S.Gen) (i : Fin n) : S.mult + 1 ≤ (σ i).1 :=
  S.gen_gt (σ i)

/-- **The staircase for `e = 5`**: for an equivalence `σ : Fin 4 ≃ S.Gen` there is a staircase
`St` in `ℕ⁴` whose points are the canonical vectors (in the coordinates `σ`), with `|T| = m`, and
which is a tile modulo `m` for the weights `p_i = σ i`. -/
theorem exists_stair5 (σ : Fin 4 ≃ S.Gen) :
    ∃ St : Stair4, (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) ∧ St.T.card = S.mult ∧
      St.Tile (fun i => (σ i).1) S.mult := by
  obtain ⟨St, hSt, hc⟩ := exists_stairN σ
  exact ⟨St, hSt, hc, stairN_tile hSt⟩

/-- For `e = 5` the four generators other than `m` can be numbered by `Fin 4`. -/
theorem exists_equiv5 (he : S.embDim = 5) : Nonempty (Fin 4 ≃ S.Gen) := exists_equiv he

/-- **The staircase of a semigroup with `e = 5`**, with its numbering of the generators. -/
theorem exists_stair5' (he : S.embDim = 5) :
    ∃ (σ : Fin 4 ≃ S.Gen) (St : Stair4), (∀ v, v ∈ St.T ↔ S.Can (upN σ v)) ∧
      St.T.card = S.mult ∧ St.Tile (fun i => (σ i).1) S.mult := by
  obtain ⟨σ⟩ := exists_equiv5 he
  exact ⟨σ, exists_stair5 σ⟩

end Wilf.NumSgp
