module

public import Wilf.Five.Reduce

@[expose] public section

/-!
# Minimal non-members of a tile (structure facts, `n = 4`)

`T ⊆ ℕⁿ` is a staircase and a tile modulo `m` for weights `p` (`StairN.Tile`). A minimal
non-member is a `g ∉ T` with `g - e_l ∈ T` for every `l` in the support of `g`. As in
`Wilf/Structure.lean` and `Wilf/Tile.lean`:

* `MinNon.rep` (disjoint supports): the point of `T` in the class of `g` vanishes on `supp g`;
* `MinNon.eq_of_mod`: two minimal non-members of one class with intersecting supports are equal;
* `MinNon.dvd_of_full`, `MinNon.full_unique`: at most one minimal non-member has full support, and
  `m` divides its weight;
* for `n = 4` (`MinNon.full4`, `MinNon.supp3`, `MinNon.supp2`): support of size 3 gives a class
  `a e_l` with `a e_l ∈ T` (`l` the remaining coordinate); support `{i, j}` gives a class in the
  complementary coordinate plane (a point `v ∈ T` with `v_i = v_j = 0`).

`stair_minNon_iff` identifies the minimal non-members of the staircase of a semigroup with the
`MinNon` of `Wilf/Structure.lean`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Wilf.StairN

variable {n : ℕ} {S : StairN n} {p : Fin n → ℕ} {m : ℕ}

/-- A minimal non-member of `T`: `g ∉ T`, and `g - e_l ∈ T` for every `l` with `g_l ≠ 0`. -/
def MinNon (S : StairN n) (g : VN n) : Prop :=
  g ∉ S.T ∧ ∀ l, g l ≠ 0 → Function.update g l (g l - 1) ∈ S.T

theorem wt_pred {u : VN n} {l : Fin n} (hu : u l ≠ 0) :
    wt p (Function.update u l (u l - 1)) + p l = wt p u := by
  have h := wt_update p u l (u l - 1)
  obtain ⟨k, hk⟩ : ∃ k, u l = k + 1 := ⟨u l - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at h
  rw [hk, Nat.add_sub_cancel]
  omega

theorem update_pred_inj {u v : VN n} {l : Fin n} (hu : u l ≠ 0) (hv : v l ≠ 0)
    (h : Function.update u l (u l - 1) = Function.update v l (v l - 1)) : u = v := by
  funext q
  have := congrFun h q
  by_cases hq : q = l
  · subst hq
    rw [Function.update_self, Function.update_self] at this
    omega
  · rwa [Function.update_of_ne hq, Function.update_of_ne hq] at this

/-- Congruent points with predecessors in `T` in a common direction are equal. -/
theorem Tile.eq_of_pred (hT : S.Tile p m) {r s : VN n} {l : Fin n} (hr : r l ≠ 0) (hs : s l ≠ 0)
    (hr' : Function.update r l (r l - 1) ∈ S.T) (hs' : Function.update s l (s l - 1) ∈ S.T)
    (h : wt p r % m = wt p s % m) : r = s := by
  refine update_pred_inj hr hs (hT.inj _ hr' _ hs' ?_)
  have h1 := wt_pred (p := p) hr
  have h2 := wt_pred (p := p) hs
  have : (wt p (Function.update r l (r l - 1)) + p l) % m
      = (wt p (Function.update s l (s l - 1)) + p l) % m := by rw [h1, h2, h]
  exact Nat.ModEq.add_right_cancel' (p l) this

/-- The point of `T` in the class of a non-member `r` vanishes in every direction in which `r`
has a predecessor in `T`. -/
theorem Tile.rep_zero (hT : S.Tile p m) {r v : VN n} (hr : r ∉ S.T) (hv : v ∈ S.T)
    (h : wt p v % m = wt p r % m) {l : Fin n} (hl : r l ≠ 0)
    (hr' : Function.update r l (r l - 1) ∈ S.T) : v l = 0 := by
  by_contra hne
  have hv' : Function.update v l (v l - 1) ∈ S.T := S.down hv (update_le_self (Nat.sub_le _ _))
  have := hT.eq_of_pred hl hne hr' hv' h.symm
  exact hr (this ▸ hv)

/-- **Disjoint supports**: the point of `T` in the class of a minimal non-member `g` vanishes on
the support of `g`. -/
theorem MinNon.rep (hT : S.Tile p m) {g : VN n} (hg : S.MinNon g) :
    ∃ v ∈ S.T, wt p v % m = wt p g % m ∧ ∀ l, g l ≠ 0 → v l = 0 := by
  obtain ⟨v, hv, hvg⟩ := hT.rep g
  exact ⟨v, hv, hvg, fun l hl => hT.rep_zero hg.1 hv hvg hl (hg.2 l hl)⟩

/-- Two minimal non-members of one class with intersecting supports are equal. -/
theorem MinNon.eq_of_mod (hT : S.Tile p m) {g h : VN n} (hg : S.MinNon g) (hh : S.MinNon h)
    (hmod : wt p g % m = wt p h % m) {l : Fin n} (hgl : g l ≠ 0) (hhl : h l ≠ 0) : g = h :=
  hT.eq_of_pred hgl hhl (hg.2 l hgl) (hh.2 l hhl) hmod

/-- A minimal non-member with full support has weight divisible by `m`. -/
theorem MinNon.dvd_of_full (hT : S.Tile p m) {g : VN n} (hg : S.MinNon g)
    (hfull : ∀ l, g l ≠ 0) : m ∣ wt p g := by
  obtain ⟨v, hv, hvg, hz⟩ := hg.rep hT
  have : v = 0 := funext fun l => hz l (hfull l)
  subst this
  rw [wt_zero, Nat.zero_mod] at hvg
  exact Nat.dvd_of_mod_eq_zero hvg.symm

/-- **At most one minimal non-member has full support** (for `n ≥ 1`). -/
theorem MinNon.full_unique (hT : S.Tile p m) (hn : 0 < n) {g h : VN n} (hg : S.MinNon g)
    (hh : S.MinNon h) (hgf : ∀ l, g l ≠ 0) (hhf : ∀ l, h l ≠ 0) : g = h :=
  hg.eq_of_mod hT hh (by rw [Nat.mod_eq_zero_of_dvd (hg.dvd_of_full hT hgf),
    Nat.mod_eq_zero_of_dvd (hh.dvd_of_full hT hhf)]) (l := ⟨0, hn⟩) (hgf _) (hhf _)

/-- A minimal non-member whose support contains every coordinate except `l` is congruent to a
multiple `a e_l ∈ T` of the remaining unit vector. -/
theorem MinNon.axis (hT : S.Tile p m) {g : VN n} (hg : S.MinNon g) {l : Fin n}
    (hs : ∀ x, x ≠ l → g x ≠ 0) :
    ∃ a, Function.update (0 : VN n) l a ∈ S.T ∧ a * p l % m = wt p g % m := by
  obtain ⟨v, hv, hvg, hz⟩ := hg.rep hT
  have e : v = Function.update (0 : VN n) l (v l) := by
    funext x
    by_cases hx : x = l
    · subst hx; rw [Function.update_self]
    · rw [Function.update_of_ne hx, Pi.zero_apply]; exact hz x (hs x hx)
  refine ⟨v l, by rw [← e]; exact hv, ?_⟩
  rw [← wt_axis, ← e]; exact hvg

/-- A minimal non-member whose support contains `i` and `j` is congruent to a point of `T` in the
coordinate plane of the other coordinates. -/
theorem MinNon.plane (hT : S.Tile p m) {g : VN n} (hg : S.MinNon g) {i j : Fin n}
    (hi : g i ≠ 0) (hj : g j ≠ 0) :
    ∃ v ∈ S.T, v i = 0 ∧ v j = 0 ∧ wt p v % m = wt p g % m := by
  obtain ⟨v, hv, hvg, hz⟩ := hg.rep hT
  exact ⟨v, hv, hz i hi, hz j hj, hvg⟩

section Four

variable {S : Stair4} {p : Fin 4 → ℕ} {m : ℕ}

/-- `n = 4`: **at most one minimal non-member has full support**, and `m` divides its weight. -/
theorem MinNon.full4 (hT : S.Tile p m) {g h : V4} (hg : S.MinNon g) (hh : S.MinNon h)
    (hgf : ∀ l, g l ≠ 0) (hhf : ∀ l, h l ≠ 0) : g = h ∧ m ∣ wt p g :=
  ⟨hg.full_unique hT (by norm_num) hh hgf hhf, hg.dvd_of_full hT hgf⟩

/-- `n = 4`: a minimal non-member with **support of size 3** is congruent to a multiple
`a e_l ∈ T` of the remaining unit vector `e_l`. -/
theorem MinNon.supp3 (hT : S.Tile p m) {g : V4} (hg : S.MinNon g)
    (hs : (univ.filter fun x => g x ≠ 0).card = 3) :
    ∃ l, g l = 0 ∧ (∀ x, x ≠ l → g x ≠ 0) ∧
      ∃ a, Function.update (0 : V4) l a ∈ S.T ∧ a * p l % m = wt p g % m := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (fun x => g x ≠ 0)
  rw [hs, card_univ, Fintype.card_fin] at h1
  obtain ⟨l, hl⟩ := card_eq_one.1 (by omega : (univ.filter fun x => ¬ g x ≠ 0).card = 1)
  have hl0 : g l = 0 := by
    have : l ∈ univ.filter fun x => ¬ g x ≠ 0 := by rw [hl]; exact mem_singleton_self l
    simpa using (mem_filter.1 this).2
  have hs' : ∀ x, x ≠ l → g x ≠ 0 := by
    intro x hx h0
    have : x ∈ univ.filter fun x => ¬ g x ≠ 0 := mem_filter.2 ⟨mem_univ x, not_not.2 h0⟩
    rw [hl, mem_singleton] at this
    exact hx this
  exact ⟨l, hl0, hs', hg.axis hT hs'⟩

/-- `n = 4`: a minimal non-member with **support of size 2**, say `{i, j}`, is congruent to a
point of `T` in the complementary coordinate plane (`v_i = v_j = 0`). -/
theorem MinNon.supp2 (hT : S.Tile p m) {g : V4} (hg : S.MinNon g)
    (hs : (univ.filter fun x => g x ≠ 0).card = 2) :
    ∃ i j, i ≠ j ∧ g i ≠ 0 ∧ g j ≠ 0 ∧ (∀ x, x ≠ i → x ≠ j → g x = 0) ∧
      ∃ v ∈ S.T, v i = 0 ∧ v j = 0 ∧ wt p v % m = wt p g % m := by
  obtain ⟨i, j, hij, he⟩ := card_eq_two.1 hs
  have hi : g i ≠ 0 := by
    have : i ∈ univ.filter fun x => g x ≠ 0 := by rw [he]; simp
    exact (mem_filter.1 this).2
  have hj : g j ≠ 0 := by
    have : j ∈ univ.filter fun x => g x ≠ 0 := by rw [he]; simp
    exact (mem_filter.1 this).2
  refine ⟨i, j, hij, hi, hj, fun x hxi hxj => ?_, hg.plane hT hi hj⟩
  by_contra h0
  have : x ∈ univ.filter fun x => g x ≠ 0 := mem_filter.2 ⟨mem_univ x, h0⟩
  rw [he, mem_insert, mem_singleton] at this
  rcases this with h | h
  · exact hxi h
  · exact hxj h

end Four

end Wilf.StairN

namespace Wilf.NumSgp

variable {S : NumSgp} {n : ℕ}

/-- The minimal non-members of the staircase of a semigroup are the minimal non-members of the
set of canonical vectors (`Wilf/Structure.lean`), in the coordinates `σ`. -/
theorem stair_minNon_iff {σ : Fin n ≃ S.Gen} {St : StairN n}
    (hSt : ∀ v, v ∈ St.T ↔ S.Can (upN σ v)) (g : VN n) :
    St.MinNon g ↔ S.MinNon (upN σ g) := by
  classical
  unfold StairN.MinNon NumSgp.MinNon
  rw [hSt]
  refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h l hl => ?_⟩
  · have hx' : g (σ.symm x) ≠ 0 := hx
    have := h (σ.symm x) hx'
    rw [hSt, upN_update, Equiv.apply_symm_apply] at this
    unfold pred
    convert this using 2
    rfl
  · have := h (σ l) (by rwa [upN_apply])
    unfold pred at this
    rw [hSt, upN_update]
    convert this using 2
    rw [upN_apply]

end Wilf.NumSgp
