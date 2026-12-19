module

public import Wilf.StairG7

/-!
# Theorem G, class (1,1,c): the part of the special axis (B1 - B7)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

/-- The class (1,1,c) with special axis `k`. -/
structure Cls11 (S : Stair) (i j k : Fin 3) : Prop where
  h : D3 i j k
  gi : S.g i = 1
  gj : S.g j = 1
  gk : 2 ≤ S.g k
  pg : S.Pg

namespace Cls11

variable (H : S.Cls11 i j k)
include H

theorem symm : S.Cls11 j i k := ⟨H.h.ij, H.gj, H.gi, H.gk, H.pg⟩

theorem full : S.Full := H.pg.full

/-- Membership. -/
theorem mem {x y z : ℕ} : pt i j x y z ∈ S.T ↔ pt i j x y 0 ∈ S.T ∧ pt i j x 0 z ∈ S.T
    ∧ pt i j 0 y z ∈ S.T ∧ ¬ (1 ≤ x ∧ 1 ≤ y ∧ S.g k ≤ z) := by
  rw [S.mem_iff H.h, H.gi, H.gj]

theorem high {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : S.g k ≤ z) : pt i j x y z ∉ S.T :=
  fun hm => (H.mem.1 hm).2.2.2 ⟨hx, hy, hz⟩

theorem p10 : pt i j 1 0 (S.g k) ∈ S.T := by
  have := H.pg j
  rw [upd_pt_j H.h, H.gi, H.gj] at this
  exact this

theorem p01 : pt i j 0 1 (S.g k) ∈ S.T := by
  have := H.pg i
  rw [upd_pt_i H.h, H.gi, H.gj] at this
  exact this

theorem p11 {z : ℕ} (hz : z < S.g k) : pt i j 1 1 z ∈ S.T := by
  have := H.pg k
  rw [upd_pt_k H.h, H.gi, H.gj] at this
  exact S.mono H.h this le_rfl le_rfl (by omega)

/-- Points of the plane `(i,k)`. -/
theorem ek (x y z : ℕ) : pt k i z x y = pt i j x y z := by
  rw [pt_jk H.h, pt_ij H.h.jk]

theorem eik (x y z : ℕ) : pt i k x z y = pt i j x y z := (pt_jk H.h x y z).symm

theorem Wki {z : ℕ} : S.W k i z ↔ pt i j 1 0 z ∈ S.T := by
  unfold W
  rw [H.ek]

theorem Wkj {z : ℕ} : S.W k j z ↔ pt i j 0 1 z ∈ S.T := by
  rw [H.symm.Wki, pt_ij H.h]

theorem nki_le (x : ℕ) {z : ℕ} : z < S.n k i x ↔ pt i j x 0 z ∈ S.T := by
  have : z < S.n k i x ↔ z < S.ln k i x 0 := Iff.rfl
  rw [this, S.lt_ln H.h.rot', H.ek]

theorem nik_le (z : ℕ) {x : ℕ} : x < S.n i k z ↔ pt i j x 0 z ∈ S.T := by
  have : x < S.n i k z ↔ x < S.ln i k z 0 := Iff.rfl
  rw [this, S.lt_ln H.h.jk, H.eik]

theorem xki_le (x : ℕ) {z : ℕ} : z < S.xi k i x ↔ pt i j x 1 z ∈ S.T := by
  have : z < S.xi k i x ↔ z < S.ln k i x 1 := Iff.rfl
  rw [this, S.lt_ln H.h.rot', H.ek]

theorem xik_le (z : ℕ) {x : ℕ} : x < S.xi i k z ↔ pt i j x 1 z ∈ S.T := by
  have : x < S.xi i k z ↔ x < S.ln i k z 1 := Iff.rfl
  rw [this, S.lt_ln H.h.jk, H.eik]

theorem axk {z : ℕ} : z < S.ax k ↔ pt i j 0 0 z ∈ S.T := by
  rw [← av_mem, av_eq H.h.rot', H.ek]

theorem axi {x : ℕ} : x < S.ax i ↔ pt i j x 0 0 ∈ S.T := by
  rw [← av_mem, av_eq H.h]

/-- Long lines above level `g_k` that do not end in a maximal element are not realized. -/
theorem not_real_ik {z : ℕ} (hz : S.g k ≤ z) (hn : 2 ≤ S.n i k z) (hT : ¬ S.Tp i k z) :
    ¬ S.Real i k z := fun hR => by
  have hx := S.xi_eq_of_real H.h.jk hR hT
  have : 1 < S.xi i k z := by omega
  exact H.high le_rfl le_rfl hz ((H.xik_le z).1 this)

theorem not_real_ki {x : ℕ} (hx : 1 ≤ x) (hn : S.g k + 1 ≤ S.n k i x) (hT : ¬ S.Tp k i x) :
    ¬ S.Real k i x := fun hR => by
  have hx' := S.xi_eq_of_real H.h.rot' hR hT
  have : S.g k < S.xi k i x := by omega
  exact H.high hx le_rfl le_rfl ((H.xki_le x).1 this)

theorem one_mem_As : 1 ∈ S.As i := by
  refine (mem_As_iff H.h.ij).2 ⟨⟨le_rfl, ?_⟩, H.full i j H.h.1, H.full i k H.h.2.1⟩
  have := H.full.ax i
  omega

theorem gk_lt_ax : S.g k < S.ax k :=
  H.axk.2 (S.mono H.h H.p10 (Nat.zero_le _) le_rfl le_rfl)

/-- The corners of the plane `(i,k)` above level `g_k`. -/
def Yc (_ : S.Cls11 i j k) : Finset V := (S.C j).filter fun t => S.g k ≤ t k

theorem mem_Yc {t : V} : t ∈ H.Yc ↔ t ∈ S.mx ∧ t j = 0 ∧ 1 ≤ t i ∧ S.g k ≤ t k := by
  unfold Yc
  rw [mem_filter, mem_C]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨a, b, c i H.h.1, d⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨a, b, fun l hl => ?_⟩, d⟩
    have := H.gk
    rcases H.h.all l with rfl | rfl | rfl
    · exact c
    · exact absurd rfl hl
    · omega

theorem Yc_C {t : V} (ht : t ∈ H.Yc) : t ∈ S.C j := (mem_filter.1 ht).1

theorem Yc_mem {t : V} (ht : t ∈ H.Yc) : pt i j (t i) 0 (t k) ∈ S.T := by
  have := C_mem H.h.jk (H.Yc_C ht)
  rwa [H.eik] at this

theorem Yc_Wki {t : V} (ht : t ∈ H.Yc) : S.W k i (t k) :=
  H.Wki.2 (S.mono H.h (H.Yc_mem ht) (H.mem_Yc.1 ht).2.2.1 le_rfl le_rfl)

end Cls11

/-- At most two corners above level `g_k`. -/
theorem Tile.Yc_le (hT : S.Tile p m) (H : S.Cls11 i j k) : H.Yc.card ≤ 2 := by
  refine hT.corners_le H.pg H.h.jk H.gj H.Yc (fun t ht => H.Yc_C ht) fun t ht => ?_
  have := H.mem_Yc.1 ht
  have := H.gi
  omega

/-! ### The tip of the special axis is maximal -/

theorem Cls11.zs_gt (H : S.Cls11 i j k) : S.g k + 1 ≤ S.n k i 1 := (H.nki_le 1).2 H.p10

/-- **B3** A row of the level `g_k - 1` reaches the top. -/
theorem Tile.row (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1) {x : ℕ} (hx : 1 ≤ x)
    (hm : pt i j x 0 (S.g k - 1) ∈ S.T) : pt i j x 0 (S.n k i 1 - 1) ∈ S.T := by
  classical
  have hzs := H.zs_gt
  have hgk := H.gk
  induction x, hx using Nat.le_induction with
  | base => exact (H.nki_le 1).1 (by omega)
  | succ x hx ih =>
    have ih' := ih (S.mono H.h hm (Nat.le_succ x) le_rfl le_rfl)
    by_contra hno
    have h1 : S.g k - 1 < S.n k i (x + 1) := (H.nki_le _).2 hm
    have h2 : ¬ S.n k i 1 - 1 < S.n k i (x + 1) := fun hh => hno ((H.nki_le _).1 hh)
    set z := S.n k i (x + 1) with hz
    have q1 : S.IsQ i k j 0 (pt i k (x + 1) z 0) := by
      refine ⟨fun hc => ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
      · rw [H.eik] at hc
        have : z < S.n k i (x + 1) := (H.nki_le _).2 hc
        omega
      · rw [pt_k H.h.jk, H.gj]; omega
      · rw [pt_i H.h.jk, H.gi]; omega
      · rw [pt_j H.h.jk]; omega
      · rw [pt_i H.h.jk, update_i H.h.jk, H.eik]
        exact S.mono H.h ih' (by omega) le_rfl (by omega)
      · rw [pt_j H.h.jk, update_j H.h.jk, H.eik]
        exact (H.nki_le _).1 (by omega)
    have q2 := tip_step H.full H.h.rot' ht (by omega) H.gi (by rw [H.gj])
    have q2' : S.IsQ i k j 0 (pt k i (S.n k i 1) 1 0) := by
      obtain ⟨a, b, c, d, e, f, g⟩ := q2
      exact ⟨a, b, c, e, d, g, f⟩
    have hcc := hT.condQ H.pg H.h.jk 0 {pt i k (x + 1) z 0, pt k i (S.n k i 1) 1 0}
      (fun r hr => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact q1
        · exact q2')
    rw [card_insert_of_notMem, card_singleton, H.gj] at hcc
    · omega
    · rw [mem_singleton]
      intro he
      have := congrFun he i
      rw [pt_i H.h.jk, pt_j H.h.rot'] at this
      omega

/-- **B4** The line in direction `i` at level `g_k - 1` does not end in a maximal element. -/
theorem Tile.not_Tp_low (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1) :
    ¬ S.Tp i k (S.g k - 1) := fun hTp => by
  have hgk := H.gk
  have hzs := H.zs_gt
  have hn : 1 < S.n i k (S.g k - 1) :=
    (H.nik_le _).2 (S.mono H.h H.p10 le_rfl le_rfl (by omega))
  have h1 : pt i j (S.n i k (S.g k - 1) - 1) 0 (S.g k - 1) ∈ S.T := (H.nik_le _).1 (by omega)
  have h2 := hT.row H ht (by omega) h1
  have h3 := S.mx_succ hTp k
  unfold en at h3
  rw [pt_j H.h.jk, update_j H.h.jk, H.eik] at h3
  exact h3 (S.mono H.h h2 le_rfl le_rfl (by omega))

/-- All corners above level `g_k` are on the top level. -/
theorem Tile.Yc_top (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1) {t : V}
    (hY : t ∈ H.Yc) : t k + 1 = S.n k i 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := H.mem_Yc.1 hY
  have hgk := H.gk
  have hm := H.Yc_mem hY
  have a : t k < S.n k i 1 := (H.nki_le 1).2 (S.mono H.h hm h3 le_rfl le_rfl)
  have b := hT.row H ht h3 (S.mono H.h hm le_rfl le_rfl (by omega))
  by_contra hne
  have h5 := S.mx_succ h1 k
  rw [upd_pt_k H.h, h2] at h5
  exact h5 (S.mono H.h b le_rfl le_rfl (by omega))

theorem Tile.Yc_one (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1) : H.Yc.card ≤ 1 := by
  rw [card_le_one]
  intro t h1 s h2
  have a := hT.Yc_top H ht h1
  have b := hT.Yc_top H ht h2
  exact C_inj H.h.rot' (H.Yc_C h1) (H.Yc_C h2) (by omega)

/-! ### The contribution of one plane -/

/-- The line in direction `i` at level `z`, together with the short line of a (B) point. -/
noncomputable def fz (S : Stair) (i j k : Fin 3) (z : ℕ) : ℤ :=
  S.wl i k j z + (if S.W k j z then 0 else S.wl j k i z)

/-- The levels with a long line in direction `i`. -/
noncomputable def Zs (S : Stair) (i k : Fin 3) : Finset ℕ :=
  (Ico (S.g k) (S.ax k)).filter fun z => S.W k i z

/-- The contribution of the plane `(i,k)`. -/
noncomputable def bet (S : Stair) (i j k : Fin 3) : ℤ :=
  ∑ z ∈ S.Zs i k, S.fz i j k z + ∑ x ∈ S.As i, S.wl k i j x - 2 * (S.gam j : ℤ)

/-- The contribution of a corner. -/
noncomputable def Vt (S : Stair) (i j k : Fin 3) (t : V) : ℤ :=
  S.fz i j k (t k) + (if S.W i j (t i) then S.wl k i j (t i) else 0)
    - (if S.W i j (t i) ∧ S.W k j (t k) then 2 else 0)

namespace Cls11
variable (H : S.Cls11 i j k)
include H

theorem As_high {t : V} (ht : t ∈ S.C j) (hW : S.W i j (t i)) : S.g k ≤ t k := by
  by_contra hlt
  obtain ⟨h1, h2, -⟩ := mem_C.1 ht
  have h3 := S.mx_succ h1 j
  rw [upd_pt_j H.h, h2] at h3
  have hm : pt i j (t i) 0 (t k) ∈ S.T := by
    have := C_mem H.h.jk ht
    rwa [H.eik] at this
  exact h3 (H.mem.2 ⟨hW, hm, S.mono H.h (H.p11 (z := t k) (by omega)) (Nat.zero_le _) le_rfl le_rfl,
    fun hh => by omega⟩)

open Classical in
theorem sum_Zs : ∑ z ∈ S.Zs i k, S.fz i j k z = ∑ t ∈ H.Yc, S.fz i j k (t k)
    + ∑ z ∈ (S.Zs i k).filter (fun z => ¬ S.Tp i k z), S.fz i j k z := by
  classical
  rw [← sum_filter_add_sum_filter_not (S.Zs i k) (fun z => S.Tp i k z)]
  congr 1
  symm
  refine sum_nbij' (fun t => t k) (fun z => S.en i k z) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hC := H.Yc_C ht
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Ico.2 ⟨(H.mem_Yc.1 ht).2.2.2, ?_⟩, H.Yc_Wki ht⟩,
      C_Tp H.h.jk hC⟩
    exact (mem_Ico.1 (C_lt_ax H.h.rot' hC)).2
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have h5 := mem_Ico.1 h3
    have hgk := H.gk
    obtain ⟨a, b, -⟩ := C_of_Tp H.h.jk (by omega) ((two_le_n H.h.jk).2 h4) h2
    refine mem_filter.2 ⟨a, ?_⟩
    rw [b]; exact h5.1
  · intro t ht
    exact (C_line H.h.jk (H.Yc_C ht)).2
  · intro z _
    exact pt_j H.h.jk _ _ _
  · intro t _
    rfl

open Classical in
theorem sum_As' : ∑ x ∈ S.As i, S.wl k i j x
    = ∑ t ∈ H.Yc, (if S.W i j (t i) then S.wl k i j (t i) else 0)
      + ∑ x ∈ (S.As i).filter (fun x => ¬ S.Tp k i x), S.wl k i j x := by
  classical
  rw [← sum_filter_add_sum_filter_not (S.As i) (fun x => S.Tp k i x)]
  congr 1
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun t => t i) (fun x => S.en k i x) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    have hC := H.Yc_C h1
    refine mem_filter.2 ⟨(mem_As_iff H.h.ij).2 ⟨mem_Ico.1 (C_lt_ax H.h.jk hC), h2, ?_⟩,
      C_Tp H.h.rot' hC⟩
    exact W_of_C H.h.jk hC
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4, h5⟩ := (mem_As_iff H.h.ij).1 h1
    obtain ⟨a, b, -⟩ := C_of_Tp H.h.rot' h3.1 ((two_le_n H.h.rot').2 h5) h2
    have hW : S.W i j (S.en k i x i) := by rw [b]; exact h4
    exact mem_filter.2 ⟨mem_filter.2 ⟨a, H.As_high a hW⟩, hW⟩
  · intro t ht
    exact (C_line H.h.rot' (H.Yc_C (mem_filter.1 ht).1)).2
  · intro x _
    exact pt_j H.h.rot' _ _ _
  · intro t _
    rfl

theorem gam_le : S.gam j ≤ (H.Yc.filter fun t => S.W i j (t i) ∧ S.W k j (t k)).card := by
  classical
  refine (gam_le_L2 H.h.jk H.gj).trans (card_le_card fun t ht => ?_)
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨mem_filter.2 ⟨h1, H.As_high h1 h2⟩, h2, h3⟩

open Classical in
theorem bet_ge : ∑ t ∈ H.Yc, S.Vt i j k t
    + ∑ z ∈ (S.Zs i k).filter (fun z => ¬ S.Tp i k z), S.fz i j k z
    + ∑ x ∈ (S.As i).filter (fun x => ¬ S.Tp k i x), S.wl k i j x ≤ S.bet i j k := by
  classical
  have h1 := H.sum_Zs
  have h2 := H.sum_As'
  have h3 := H.gam_le
  have h4 : ∑ t ∈ H.Yc, S.Vt i j k t = ∑ t ∈ H.Yc, S.fz i j k (t k)
      + ∑ t ∈ H.Yc, (if S.W i j (t i) then S.wl k i j (t i) else 0)
      - 2 * ((H.Yc.filter fun t => S.W i j (t i) ∧ S.W k j (t k)).card : ℤ) := by
    unfold Vt
    rw [sum_sub_distrib, sum_add_distrib,
      ← sum_filter (s := H.Yc) (fun t : V => S.W i j (t i) ∧ S.W k j (t k)) (fun _ => (2 : ℤ)),
      sum_const, nsmul_eq_mul]
    ring
  have h5 : (S.gam j : ℤ) ≤ (H.Yc.filter fun t => S.W i j (t i) ∧ S.W k j (t k)).card := by
    exact_mod_cast h3
  unfold bet
  linarith

end Cls11

namespace Cls11
variable (H : S.Cls11 i j k)
include H

theorem mem_Zs {z : ℕ} : z ∈ S.Zs i k ↔ (S.g k ≤ z ∧ z < S.ax k) ∧ S.W k i z := by
  unfold Zs; rw [mem_filter, mem_Ico]

theorem fz_notTp {z : ℕ} (hz : z ∈ S.Zs i k) (hT : ¬ S.Tp i k z) : 7 ≤ S.fz i j k z := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := H.mem_Zs.1 hz
  have hn := (two_le_n H.h.jk).2 h3
  unfold fz
  by_cases hj : S.W k j z
  · rw [ite_eq_left hj]
    have := wl_N H.h.jk h2 (H.not_real_ik h1 hn hT)
    omega
  · rw [ite_eq_right hj]
    have := wpoint_B' H.h.jk h2 hn (n_eq_one H.h.rot h2 hj) hT
    linarith

theorem As_notTp {x : ℕ} (hx : x ∈ S.As i) (hT : ¬ S.Tp k i x) : 0 ≤ S.wl k i j x :=
  wline_A H.h.rot' ((mem_As_iff H.h.ij).1 hx).1.2 hT

theorem As_notTp7 {x : ℕ} (hx : x ∈ S.As i) (hT : ¬ S.Tp k i x) (hn : S.g k + 1 ≤ S.n k i x) :
    7 ≤ S.wl k i j x := by
  obtain ⟨h1, -⟩ := (mem_As_iff H.h.ij).1 hx
  have := wl_N H.h.rot' h1.2 (H.not_real_ki h1.1 hn hT)
  have := H.gk
  omega

/-- The line in direction `i` of a corner. -/
theorem fz_corner {t : V} (ht : t ∈ H.Yc) : (if S.W k j (t k) then psi3 (t i) else bB (t i + 1))
    ≤ S.fz i j k (t k) := by
  have hC := H.Yc_C ht
  obtain ⟨-, -, h3, h4⟩ := H.mem_Yc.1 ht
  have hgk := H.gk
  have hl := (C_line H.h.jk hC).1
  have hTp := C_Tp H.h.jk hC
  have hax := (mem_Ico.1 (C_lt_ax H.h.rot' hC)).2
  unfold fz
  by_cases hj : S.W k j (t k)
  · rw [ite_eq_left hj, ite_eq_left hj]
    have a := wl_Tp H.h.jk (by omega) hax hTp
    have x1 : 0 < S.xi i k (t k) := (H.xik_le _).2 (H.Wkj.1 hj)
    have x2 : ¬ 1 < S.xi i k (t k) := fun hh => H.high le_rfl le_rfl h4 ((H.xik_le _).1 hh)
    have hf : S.fr i k (t k) = t i := by unfold fr; omega
    rw [hf] at a
    linarith
  · rw [ite_eq_right hj, ite_eq_right hj]
    have := wpoint_B H.h.jk (by omega) hax (by omega : 2 ≤ S.n i k (t k))
      (n_eq_one H.h.rot hax hj) hTp
    rw [hl] at this
    exact this

theorem fz_corner' {t : V} (ht : t ∈ H.Yc) : -2 ≤ S.fz i j k (t k)
    ∧ (t i ≠ 2 → -1 ≤ S.fz i j k (t k)) := by
  have h1 := H.fz_corner ht
  have h3 := (H.mem_Yc.1 ht).2.2.1
  by_cases hj : S.W k j (t k)
  · rw [ite_eq_left hj] at h1
    exact ⟨(psi3_ge _).trans h1, fun h2 => (psi3_ge' h2).trans h1⟩
  · rw [ite_eq_right hj] at h1
    have : -1 ≤ bB (t i + 1) := by
      rcases Nat.lt_or_ge (t i) 2 with hh | hh
      · have : t i = 1 := by omega
        rw [this, bB_two]
      · have := bB_big (n := t i + 1) (by omega); linarith
    exact ⟨by linarith, fun _ => by linarith⟩

theorem wl_corner {t : V} (ht : t ∈ H.Yc) : -2 ≤ S.wl k i j (t i) := by
  have hC := H.Yc_C ht
  have hx := mem_Ico.1 (C_lt_ax H.h.jk hC)
  exact (psi3_ge _).trans (wl_Tp H.h.rot' hx.1 hx.2 (C_Tp H.h.rot' hC))

theorem Vt_ge {t : V} (ht : t ∈ H.Yc) : -6 ≤ S.Vt i j k t ∧ (t i ≠ 2 → -5 ≤ S.Vt i j k t)
    ∧ (¬ S.W i j (t i) → -2 ≤ S.Vt i j k t) := by
  have h1 := H.fz_corner' ht
  have h2 := H.wl_corner ht
  unfold Vt
  refine ⟨?_, fun h3 => ?_, fun h3 => ?_⟩
  · split_ifs <;> linarith [h1.1]
  · have := h1.2 h3
    split_ifs <;> linarith
  · rw [ite_eq_right h3, ite_eq_right (fun hh => h3 hh.1)]
    linarith [h1.1]

/-- The smallest corner. -/
theorem Vt_min (ht : pt i j 1 0 (S.g k) ∈ H.Yc) : -4 ≤ S.Vt i j k (pt i j 1 0 (S.g k)) := by
  have h1 := (H.fz_corner' ht).2 (by rw [pt_i H.h]; omega)
  have hC := H.Yc_C ht
  have hx := mem_Ico.1 (C_lt_ax H.h.jk hC)
  have hTp := C_Tp H.h.rot' hC
  have a := wl_Tp H.h.rot' hx.1 hx.2 hTp
  have hl := (C_line H.h.rot' hC).1
  rw [pt_i H.h] at a hl
  rw [pt_k H.h] at hl
  have hgk := H.gk
  have x1 : S.g k - 1 < S.xi k i 1 := (H.xki_le 1).2 (H.p11 (by omega))
  have hf : S.fr k i 1 ≠ 2 := by unfold fr; omega
  have b := psi3_ge' hf
  unfold Vt
  rw [pt_k H.h] at h1 ⊢
  rw [pt_i H.h]
  split_ifs <;> linarith

end Cls11

/-- **B5** The contribution of a plane, if the tip of the special axis is maximal. -/
theorem Tile.bet_tau1 (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1) :
    -4 ≤ S.bet i j k ∧ (pt i j 1 0 (S.g k) ∉ S.mx → 1 ≤ S.bet i j k) := by
  classical
  have h0 := H.bet_ge
  have hgk := H.gk
  have hone := hT.Yc_one H ht
  have nz : ∀ z ∈ (S.Zs i k).filter (fun z => ¬ S.Tp i k z), 0 ≤ S.fz i j k z := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hz
    have := H.fz_notTp h1 h2
    linarith
  have nx : ∀ x ∈ (S.As i).filter (fun x => ¬ S.Tp k i x), 0 ≤ S.wl k i j x := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact H.As_notTp h1 h2
  have NZ := sum_nonneg nz
  have NX := sum_nonneg nx
  have hV : -6 ≤ ∑ t ∈ H.Yc, S.Vt i j k t := by
    rcases card_le_one_iff_subset_singleton.1 hone with ⟨t, hs⟩
    rcases H.Yc.eq_empty_or_nonempty with he | ⟨s, hsY⟩
    · rw [he, sum_empty]; norm_num
    · have e : H.Yc = {s} := by
        refine Subset.antisymm (fun u hu => ?_) (singleton_subset_iff.2 hsY)
        rw [mem_singleton, mem_singleton.1 (hs hu), mem_singleton.1 (hs hsY)]
      rw [e, sum_singleton]
      exact (H.Vt_ge hsY).1
  by_cases hm : pt i j 1 0 (S.g k) ∈ S.mx
  · refine ⟨?_, fun hn => absurd hm hn⟩
    have hY : pt i j 1 0 (S.g k) ∈ H.Yc := H.mem_Yc.2 ⟨hm, pt_j H.h _ _ _, by rw [pt_i H.h],
      by rw [pt_k H.h]⟩
    have e : H.Yc = {pt i j 1 0 (S.g k)} :=
      eq_singleton_iff_unique_mem.2 ⟨hY, fun u hu => card_le_one.1 hone _ hu _ hY⟩
    have hV' : ∑ t ∈ H.Yc, S.Vt i j k t = S.Vt i j k (pt i j 1 0 (S.g k)) := by
      conv_lhs => rw [show H.Yc = {pt i j 1 0 (S.g k)} from e]
      rw [sum_singleton]
    have := H.Vt_min hY
    linarith
  · have key : 1 ≤ S.bet i j k := by
      have hex : ∃ l, Function.update (pt i j 1 0 (S.g k)) l (pt i j 1 0 (S.g k) l + 1) ∈ S.T := by
        by_contra hc
        push Not at hc
        exact hm (S.mx_of_succ H.p10 hc)
      obtain ⟨l, hl⟩ := hex
      rcases H.h.all l with rfl | rfl | rfl
      · -- (2,0,c) ∈ T
        rw [pt_i H.h, update_i H.h] at hl
        have hTp : ¬ S.Tp k l 1 := fun hTp => by
          have h2 := hT.row H ht (by omega) (S.mono H.h hl le_rfl le_rfl (Nat.sub_le _ 1))
          have h3 := S.mx_succ hTp l
          unfold en at h3
          rw [pt_j H.h.rot', update_j H.h.rot', H.ek] at h3
          exact h3 h2
        have h7 := H.As_notTp7 H.one_mem_As hTp H.zs_gt
        have := single_le_sum nx (mem_filter.2 ⟨H.one_mem_As, hTp⟩)
        linarith
      · exfalso
        rw [pt_j H.h, update_j H.h] at hl
        exact H.high le_rfl (by omega) le_rfl hl
      · -- (1,0,c+1) ∈ T
        rw [pt_k H.h, update_k H.h] at hl
        have hZ : S.g l ∈ S.Zs i l := H.mem_Zs.2 ⟨⟨le_rfl, H.gk_lt_ax⟩, H.Wki.2 H.p10⟩
        have hTp : ¬ S.Tp i l (S.g l) := fun hTp => by
          have hn := (two_le_n H.h.jk).2 (H.mem_Zs.1 hZ).2
          obtain ⟨a, b, -⟩ := C_of_Tp H.h.jk (by omega) hn hTp
          have hY : S.en i l (S.g l) ∈ H.Yc := mem_filter.2 ⟨a, by rw [b]⟩
          have h1 := hT.Yc_top H ht hY
          rw [b] at h1
          have h2 : S.g l + 1 < S.n l i 1 := (H.nki_le 1).2 hl
          omega
        have h7 := H.fz_notTp hZ hTp
        have := single_le_sum nz (mem_filter.2 ⟨hZ, hTp⟩)
        linarith
    exact ⟨by linarith, fun _ => key⟩

/-- The contribution of a plane without conditions. -/
theorem Cls11.bet_ge' (H : S.Cls11 i j k) : -5 * (H.Yc.card : ℤ) - 1 ≤ S.bet i j k := by
  classical
  have h0 := H.bet_ge
  have NZ : 0 ≤ ∑ z ∈ (S.Zs i k).filter (fun z => ¬ S.Tp i k z), S.fz i j k z :=
    sum_nonneg fun z hz => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      have := H.fz_notTp h1 h2
      linarith
  have NX : 0 ≤ ∑ x ∈ (S.As i).filter (fun x => ¬ S.Tp k i x), S.wl k i j x :=
    sum_nonneg fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact H.As_notTp h1 h2
  have h1 : ∑ t ∈ H.Yc, (-5 - (if t i = 2 then (1 : ℤ) else 0)) ≤ ∑ t ∈ H.Yc, S.Vt i j k t := by
    refine sum_le_sum fun t ht => ?_
    have := H.Vt_ge ht
    by_cases h2 : t i = 2
    · rw [ite_eq_left h2]; linarith [this.1]
    · rw [ite_eq_right h2]; linarith [this.2.1 h2]
  have h2 : (H.Yc.filter fun t => t i = 2).card ≤ 1 := by
    rw [card_le_one]
    intro t h1 s h2
    obtain ⟨a, b⟩ := mem_filter.1 h1
    obtain ⟨c, d⟩ := mem_filter.1 h2
    exact C_inj H.h.jk (H.Yc_C a) (H.Yc_C c) (by omega)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
  have h3 : ((H.Yc.filter fun t => t i = 2).card : ℤ) ≤ 1 := by exact_mod_cast h2
  linarith

/-- The same if `e_i` is the only (A) point of the axis `i`. -/
theorem Cls11.bet_ge'' (H : S.Cls11 i j k) (hA : S.As i = {1}) :
    -2 * (H.Yc.card : ℤ) - 3 ≤ S.bet i j k := by
  classical
  have h0 := H.bet_ge
  have NZ : 0 ≤ ∑ z ∈ (S.Zs i k).filter (fun z => ¬ S.Tp i k z), S.fz i j k z :=
    sum_nonneg fun z hz => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      have := H.fz_notTp h1 h2
      linarith
  have NX : 0 ≤ ∑ x ∈ (S.As i).filter (fun x => ¬ S.Tp k i x), S.wl k i j x :=
    sum_nonneg fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact H.As_notTp h1 h2
  have h1 : ∑ t ∈ H.Yc, (-2 - (if t i = 1 then (3 : ℤ) else 0)) ≤ ∑ t ∈ H.Yc, S.Vt i j k t := by
    refine sum_le_sum fun t ht => ?_
    have := H.Vt_ge ht
    by_cases h2 : t i = 1
    · rw [ite_eq_left h2]; linarith [this.2.1 (by omega)]
    · rw [ite_eq_right h2]
      have : ¬ S.W i j (t i) := fun hW => by
        have hC := H.Yc_C ht
        have : t i ∈ S.As i := (mem_As_iff H.h.ij).2 ⟨mem_Ico.1 (C_lt_ax H.h.jk hC), hW, W_of_C H.h.jk hC⟩
        rw [hA, mem_singleton] at this
        exact h2 this
      linarith [(H.Vt_ge ht).2.2 this]
  have h2 : (H.Yc.filter fun t => t i = 1).card ≤ 1 := by
    rw [card_le_one]
    intro t h1 s h2
    obtain ⟨a, b⟩ := mem_filter.1 h1
    obtain ⟨c, d⟩ := mem_filter.1 h2
    exact C_inj H.h.jk (H.Yc_C a) (H.Yc_C c) (by omega)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul] at h1
  have h3 : ((H.Yc.filter fun t => t i = 1).card : ℤ) ≤ 1 := by exact_mod_cast h2
  linarith

/-- Two corners make the special axis long. -/
theorem Cls11.ax_ge (H : S.Cls11 i j k) (h2 : 2 ≤ H.Yc.card) : S.g k + 2 ≤ S.ax k := by
  obtain ⟨t, ht, s, hs, hne⟩ := one_lt_card.1 h2
  have a := (H.mem_Yc.1 ht).2.2.2
  have b := (H.mem_Yc.1 hs).2.2.2
  have c := (mem_Ico.1 (C_lt_ax H.h.rot' (H.Yc_C ht))).2
  have d := (mem_Ico.1 (C_lt_ax H.h.rot' (H.Yc_C hs))).2
  have e : t k ≠ s k := fun he => hne (C_inj H.h.rot' (H.Yc_C ht) (H.Yc_C hs) he)
  omega

/-- The part of the special axis. -/
noncomputable def B3 (S : Stair) (i j k : Fin 3) : ℤ := S.tp k
  + ∑ c ∈ Ico (S.g k) (S.ax k), (S.wl i k j c + S.wl j k i c)
  + ∑ x ∈ S.As i, S.wl k i j x + ∑ y ∈ S.As j, S.wl k j i y - 2 * (S.gam i : ℤ) - 2 * (S.gam j : ℤ)

theorem Cls11.B3_ge (H : S.Cls11 i j k) : S.tp k + S.bet i j k + S.bet j i k ≤ S.B3 i j k := by
  classical
  have hgk := H.gk
  have key : ∑ z ∈ S.Zs i k, S.fz i j k z + ∑ z ∈ S.Zs j k, S.fz j i k z
      ≤ ∑ c ∈ Ico (S.g k) (S.ax k), (S.wl i k j c + S.wl j k i c) := by
    unfold Zs
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hz' := mem_Ico.1 hz
    unfold fz
    by_cases a : S.W k i z <;> by_cases b : S.W k j z
    · rw [ite_eq_left a, ite_eq_left b, ite_eq_left b, ite_eq_left a]; linarith
    · rw [ite_eq_left a, ite_eq_right b, ite_eq_right b]; linarith
    · rw [ite_eq_right a, ite_eq_left b, ite_eq_right a]; linarith
    · rw [ite_eq_right a, ite_eq_right b]
      have := wpoint_C H.h.jk (n_eq_one H.h.jk hz'.2 a) (n_eq_one H.h.rot hz'.2 b)
      linarith
  unfold B3 bet
  linarith

/-- **B6a** -/
theorem Tile.B3_a (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1) : -4 ≤ S.B3 i j k := by
  have h1 := hT.bet_tau1 H ht
  have h2 := hT.bet_tau1 H.symm ht
  have h3 := H.B3_ge
  have h4 : S.tp k = 4 := by
    rcases tp_cases H.full.ax k with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  linarith [h1.1, h2.1]

/-- **B6c** -/
theorem Tile.B3_c (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1)
    (hn : ¬ (pt i j 1 0 (S.g k) ∈ S.mx ∧ pt i j 0 1 (S.g k) ∈ S.mx)) : 1 ≤ S.B3 i j k := by
  have h1 := hT.bet_tau1 H ht
  have h2 := hT.bet_tau1 H.symm ht
  rw [← pt_ij H.h] at h2
  have h3 := H.B3_ge
  have h4 : S.tp k = 4 := by
    rcases tp_cases H.full.ax k with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  by_cases ha : pt i j 1 0 (S.g k) ∈ S.mx
  · have hb : pt i j 0 1 (S.g k) ∉ S.mx := fun hb => hn ⟨ha, hb⟩
    linarith [h1.1, h2.2 hb]
  · linarith [h1.2 ha, h2.1]

/-- **B6b** -/
theorem Tile.B3_b (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 1)
    (hn : pt i j 2 0 (S.g k - 1) ∈ S.T ∨ pt i j 0 2 (S.g k - 1) ∈ S.T) : 1 ≤ S.B3 i j k := by
  have hgk := H.gk
  refine hT.B3_c H ht fun hc => ?_
  rcases hn with h | h
  · have h2 := hT.row H ht (by omega) h
    have h3 := S.mx_succ hc.1 i
    rw [pt_i H.h, update_i H.h] at h3
    have := H.zs_gt
    exact h3 (S.mono H.h h2 le_rfl le_rfl (by omega))
  · rw [pt_ij H.h] at h
    have h2 := hT.row H.symm ht (by omega) h
    have h3 := S.mx_succ hc.2 j
    rw [pt_j H.h, update_j H.h, pt_ij H.h] at h3
    have := H.symm.zs_gt
    exact h3 (S.mono H.symm.h h2 le_rfl le_rfl (by omega))

/-- **B7a** -/
theorem Tile.B3_0 (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 0) : 2 ≤ S.B3 i j k := by
  have h1 := H.bet_ge'
  have h2 := H.symm.bet_ge'
  have h3 := H.B3_ge
  have a1 := hT.Yc_le H
  have a2 := hT.Yc_le H.symm
  have hgk := H.gk
  have hax := H.gk_lt_ax
  have h4 : S.tp k = 6 * (S.ax k : ℤ) := by
    rcases tp_cases H.full.ax k with ⟨h, -⟩ | ⟨-, h, -⟩
    · omega
    · exact h
  have b1 : 2 ≤ H.Yc.card → S.g k + 2 ≤ S.ax k := H.ax_ge
  have b2 : 2 ≤ H.symm.Yc.card → S.g k + 2 ≤ S.ax k := H.symm.ax_ge
  generalize H.Yc.card = n1 at *
  generalize H.symm.Yc.card = n2 at *
  by_cases c1 : 2 ≤ n1
  · have := b1 c1
    omega
  · by_cases c2 : 2 ≤ n2
    · have := b2 c2
      omega
    · omega

/-- **B7b** -/
theorem Tile.B3_01 (hT : S.Tile p m) (H : S.Cls11 i j k) (ht : S.tau k = 0)
    (hi : S.As i = {1}) (hj : S.As j = {1}) : 8 ≤ S.B3 i j k := by
  have h1 := H.bet_ge'' hi
  have h2 := H.symm.bet_ge'' hj
  have h3 := H.B3_ge
  have a1 := hT.Yc_le H
  have a2 := hT.Yc_le H.symm
  have hgk := H.gk
  have hax := H.gk_lt_ax
  have h4 : S.tp k = 6 * (S.ax k : ℤ) := by
    rcases tp_cases H.full.ax k with ⟨h, -⟩ | ⟨-, h, -⟩
    · omega
    · exact h
  have b1 : 2 ≤ H.Yc.card → S.g k + 2 ≤ S.ax k := H.ax_ge
  have b2 : 2 ≤ H.symm.Yc.card → S.g k + 2 ≤ S.ax k := H.symm.ax_ge
  generalize H.Yc.card = n1 at *
  generalize H.symm.Yc.card = n2 at *
  by_cases c1 : 2 ≤ n1
  · have := b1 c1
    omega
  · by_cases c2 : 2 ≤ n2
    · have := b2 c2
      omega
    · omega

end Wilf.Stair
