module

public import Wilf.Nog9

/-!
# Tile properties of the staircase of a numerical semigroup

The points of `T` represent every class modulo `m` exactly once. Consequences for the inner corners
of the slices of `T` and for the full-support minimal non-member `g`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable {S : Stair} {p : Fin 3 → ℕ} {m : ℕ} {i j k : Fin 3}

/-- `T` is a set of representatives modulo `m`. -/
structure Tile (S : Stair) (p : Fin 3 → ℕ) (m : ℕ) : Prop where
  inj : ∀ u ∈ S.T, ∀ v ∈ S.T, wt p u % m = wt p v % m → u = v
  rep : ∀ u : V, ∃ v ∈ S.T, wt p v % m = wt p u % m

theorem wt_update (u : V) (i : Fin 3) (a : ℕ) :
    wt p (Function.update u i a) + u i * p i = wt p u + a * p i := by
  have h := d3c i
  unfold wt
  rw [sum3 h, sum3 h, Function.update_self, Function.update_of_ne h.1.symm,
    Function.update_of_ne h.2.1.symm]
  ring

theorem wt_pred {u : V} {i : Fin 3} (hu : 1 ≤ u i) :
    wt p (Function.update u i (u i - 1)) + p i = wt p u := by
  have h := wt_update (p := p) u i (u i - 1)
  obtain ⟨n, hn⟩ : ∃ n, u i = n + 1 := ⟨u i - 1, by omega⟩
  rw [hn] at h ⊢
  simp only [Nat.add_sub_cancel] at h ⊢
  nlinarith

theorem update_pred_inj {u v : V} {i : Fin 3} (hu : 1 ≤ u i) (hv : 1 ≤ v i)
    (h : Function.update u i (u i - 1) = Function.update v i (v i - 1)) : u = v := by
  funext q
  have := congrFun h q
  by_cases hq : q = i
  · subst hq
    rw [Function.update_self, Function.update_self] at this
    omega
  · rwa [Function.update_of_ne hq, Function.update_of_ne hq] at this

/-- Congruent points with a common predecessor direction. -/
theorem Tile.eq_of_pred (hT : S.Tile p m) {r s : V} (hr : 1 ≤ r i) (hs : 1 ≤ s i)
    (hr' : Function.update r i (r i - 1) ∈ S.T) (hs' : Function.update s i (s i - 1) ∈ S.T)
    (h : wt p r % m = wt p s % m) : r = s := by
  refine update_pred_inj hr hs (hT.inj _ hr' _ hs' ?_)
  have h1 := wt_pred (p := p) hr
  have h2 := wt_pred (p := p) hs
  have : (wt p (Function.update r i (r i - 1)) + p i) % m
      = (wt p (Function.update s i (s i - 1)) + p i) % m := by rw [h1, h2, h]
  exact Nat.ModEq.add_right_cancel' (p i) this

/-- The representative of a non-member has coordinate 0 where the non-member has a predecessor
in `T`. -/
theorem Tile.rep_zero (hT : S.Tile p m) {r v : V} (hr : r ∉ S.T) (hv : v ∈ S.T)
    (h : wt p v % m = wt p r % m) (hi : 1 ≤ r i) (hr' : Function.update r i (r i - 1) ∈ S.T) :
    v i = 0 := by
  by_contra hne
  have hv' : Function.update v i (v i - 1) ∈ S.T :=
    S.down hv (update_le_iff.2 ⟨Nat.sub_le _ _, fun q _ => le_rfl⟩)
  have := hT.eq_of_pred hi (Nat.one_le_iff_ne_zero.2 hne) hr' hv' h.symm
  exact hr (this ▸ hv)

/-- An inner corner of a slice is congruent to a point of the axis. -/
theorem Tile.inner (hT : S.Tile p m) (h : D3 i j k) {r : V} (hr : r ∉ S.T) (hi : 1 ≤ r i)
    (hj : 1 ≤ r j) (hri : Function.update r i (r i - 1) ∈ S.T)
    (hrj : Function.update r j (r j - 1) ∈ S.T) :
    ∃ a, a < S.ax k ∧ wt p (av k a) % m = wt p r % m := by
  obtain ⟨v, hv, hvr⟩ := hT.rep r
  have h1 := hT.rep_zero hr hv hvr hi hri
  have h2 := hT.rep_zero hr hv hvr hj hrj
  have e : v = av k (v k) := by
    rw [av_eq h.rot']
    apply ext3 h.rot'
    · rw [pt_i h.rot']
    · rw [pt_j h.rot']; exact h1
    · rw [pt_k h.rot']; exact h2
  refine ⟨v k, S.coord_lt_ax hv k, ?_⟩
  rw [← e]; exact hvr

/-- `g` has the class 0, if it is minimal. -/
theorem Tile.g_zero (hT : S.Tile p m) (hg : ∀ l, Function.update S.g l (S.g l - 1) ∈ S.T) :
    wt p S.g % m = 0 := by
  obtain ⟨v, hv, hvr⟩ := hT.rep S.g
  have : v = 0 := funext fun l => hT.rep_zero S.gnot hv hvr (S.gpos l) (hg l)
  rw [this] at hvr
  rw [← hvr]
  simp [wt]

theorem wt_av (k : Fin 3) (a : ℕ) : wt p (av k a) = a * p k := by
  have h := d3c k
  unfold wt
  rw [sum3 h, av_eq h, pt_i h, pt_j h, pt_k h]
  ring

/-- The points of condition (Q). -/
def IsQ (S : Stair) (i j k : Fin 3) (z : ℕ) (r : V) : Prop :=
  r ∉ S.T ∧ z ≤ r k ∧ r k < S.g k ∧ S.g i ≤ r i ∧ S.g j ≤ r j
    ∧ Function.update r i (r i - 1) ∈ S.T ∧ Function.update r j (r j - 1) ∈ S.T

/-- **Condition (Q)**: there are at most `g_k - z` inner corners `r ≥ (g_i, g_j)` in the slices
`z ≤ r_k < g_k`. -/
theorem Tile.condQ (hT : S.Tile p m) (hg : ∀ l, Function.update S.g l (S.g l - 1) ∈ S.T)
    (h : D3 i j k) (z : ℕ) (X : Finset V) (hX : ∀ r ∈ X, S.IsQ i j k z r) :
    X.card ≤ S.g k - z := by
  classical
  have hgi := S.gpos i
  have hgj := S.gpos j
  have key : ∀ r ∈ X, ∃ a, a < S.ax k ∧ wt p (av k a) % m = wt p r % m
      ∧ S.ax k ≤ a + (S.g k - z) := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hX r hr
    obtain ⟨a, ha, hav⟩ := hT.inner h h1 (by omega) (by omega) h6 h7
    refine ⟨a, ha, hav, ?_⟩
    by_contra hlt
    have hlt' : a + (S.g k - r k) < S.ax k := by omega
    -- the point r + (g_k - r_k) e_k - g
    set v : V := pt i j (r i - S.g i) (r j - S.g j) 0 with hv
    have hvT : v ∈ S.T := by
      rw [upd_pt_i h] at h6
      exact S.mono h h6 (by omega) (by omega) (Nat.zero_le _)
    have hwt : wt p v + wt p S.g = wt p r + (S.g k - r k) * p k := by
      unfold wt
      rw [sum3 h, sum3 h, sum3 h, hv, pt_i h, pt_j h, pt_k h]
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h4
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h5
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h3.le
      rw [hx, hy, hw]
      simp only [Nat.add_sub_cancel_left]
      ring
    have hc : wt p (av k (a + (S.g k - r k))) % m = wt p v % m := by
      have e1 : wt p (av k (a + (S.g k - r k))) = wt p (av k a) + (S.g k - r k) * p k := by
        rw [wt_av, wt_av]; ring
      have e2 : (wt p v + wt p S.g) % m = wt p v % m := by
        rw [Nat.add_mod, hT.g_zero hg, Nat.add_zero, Nat.mod_mod]
      rw [e1, Nat.add_mod, hav, ← Nat.add_mod, ← hwt, e2]
    have hve := hT.inj _ (av_mem.2 hlt') _ hvT hc
    have hk := congrFun hve k
    rw [hv, pt_k h, av_eq h.rot', pt_i h.rot'] at hk
    omega
  choose! f hf using key
  have hmem : ∀ r ∈ X, f r ∈ Ico (S.ax k - (S.g k - z)) (S.ax k) := fun r hr => by
    obtain ⟨h1, -, h3⟩ := hf r hr
    exact mem_Ico.2 ⟨by omega, h1⟩
  have hinj : Set.InjOn f X := by
    intro r hr s hs he
    obtain ⟨-, r2, -⟩ := hf r hr
    obtain ⟨-, s2, -⟩ := hf s hs
    obtain ⟨-, -, -, h4, -, h6, -⟩ := hX r hr
    obtain ⟨-, -, -, g4, -, g6, -⟩ := hX s hs
    refine hT.eq_of_pred (i := i) (by omega) (by omega) h6 g6 ?_
    rw [← r2, ← s2, he]
  have := card_le_card_of_injOn f hmem hinj
  rw [Nat.card_Ico] at this
  omega

/-- If `NoG` fails, `g` is a minimal non-member: all its predecessors are in `T`. -/
theorem pred_g_mem (hN : ¬ S.NoG) (l : Fin 3) : Function.update S.g l (S.g l - 1) ∈ S.T := by
  unfold NoG at hN
  push Not at hN
  obtain ⟨u, hu, hn⟩ := hN
  have hgu : S.g ≤ u := by
    by_contra hc
    exact hn (S.star u hu hc)
  refine S.star _ (fun q => S.down (hu q) fun r => ?_) fun hc => ?_
  · by_cases hr : r = q
    · subst hr; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hr, Function.update_of_ne hr]
      by_cases hl : r = l
      · subst hl; rw [Function.update_self]; exact (Nat.sub_le _ _).trans (hgu r)
      · rw [Function.update_of_ne hl]; exact hgu r
  · have h1 : S.g l ≤ Function.update S.g l (S.g l - 1) l := hc l
    rw [Function.update_self] at h1
    have := S.gpos l
    omega

end Wilf.Stair

namespace Wilf.NumSgp

variable {S : NumSgp}

/-- The staircase of a numerical semigroup is a tile. -/
theorem stair_tile {σ : Fin 3 ≃ S.Gen} {St : Stair} (hSt : ∀ v, v ∈ St.T ↔ S.Can (up σ v)) :
    St.Tile (fun i => (σ i).1) S.mult where
  inj := fun u hu v hv h => by
    have e := ((hSt u).1 hu).eq_of_mod ((hSt v).1 hv) (by rw [val_up, val_up]; exact h)
    funext i
    have := congrFun e (σ i)
    unfold up at this
    rwa [Equiv.symm_apply_apply] at this
  rep := fun u => by
    obtain ⟨r, hr, hrm⟩ := S.exists_can_mod (up σ u)
    refine ⟨fun i => r (σ i), ?_, ?_⟩
    · rw [hSt]
      have : up σ (fun i => r (σ i)) = r := by
        funext x; show r (σ (σ.symm x)) = r x; rw [Equiv.apply_symm_apply]
      rw [this]; exact hr
    · have : up σ (fun i => r (σ i)) = r := by
        funext x; show r (σ (σ.symm x)) = r x; rw [Equiv.apply_symm_apply]
      rw [← val_up, ← val_up, this, hrm]

end Wilf.NumSgp
