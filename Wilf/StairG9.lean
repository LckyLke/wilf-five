module

public import Wilf.StairG8
public import Wilf.StairBalance

/-!
# Theorem G: the class (1,b,c)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

/-- An (A) line of class alpha with a maximal end is longer than the first line of the same
direction in the other plane. -/
theorem alpha_len (h : D3 i j k) {c : ℕ} (hA : S.ArC i j k c) (hb : ¬ S.Be j k c) :
    S.n i k 1 < S.n i j c := by
  obtain ⟨hT, hn, hn'⟩ := hA
  have hlt := S.xi_lt_of_Tp h (by omega) hT
  have hx := S.xi_class h hn' hlt
  rw [ite_eq_right (show ¬ (S.g k = 1 ∧ S.g j ≤ c) from hb)] at hx
  have e : S.ln i j 0 1 = S.n i k 1 := S.ln_swap h 0 1
  omega

/-- **Lemma alpha**. -/
theorem alpha_unique (h : D3 i j k) {c c' : ℕ} (hc : 1 ≤ c) (hc' : 1 ≤ c')
    (hA : S.ArC i j k c) (hb : ¬ S.Be j k c) (hA' : S.ArC i k j c') (hb' : ¬ S.Be k j c') :
    False := by
  have h1 := alpha_len h hA hb
  have h2 := alpha_len h.jk hA' hb'
  have h3 : S.n i j c ≤ S.n i j 1 := S.ln_anti h hc le_rfl
  have h4 : S.n i k c' ≤ S.n i k 1 := S.ln_anti h.jk hc' le_rfl
  omega

/-- A maximal element does not own two lines of the same direction. -/
theorem own_unique (h : D3 i j k) {t : V} (h1 : S.Own t i j) (h2 : S.Own t i k) : False := by
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
  · exact h.2.2 (a.trans c.symm)
  · exact d.1 b
  · exact b.1 d
  · exact h.2.2 (a.trans c.symm)

/-- The special case: two lines of direction `k` in the plane `(j,k)` have maximal ends. -/
theorem Tile.specialB_half (hT : S.Tile p m) (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1)
    (hi : S.g i = 2) (hj : S.g j = 2) (htj : S.tau j = 1) (h121 : pt i j 1 2 1 ∈ S.T)
    (hmi : ∀ t ∈ S.mx, (∀ l, 1 ≤ t l) → t = pt i j 1 2 1 ∨ t = pt i j 2 1 1)
    (hT1 : S.Tp k j 1) (hT2 : S.Tp k j 2) (hn2 : 3 ≤ S.n k j 2)
    (hR1 : ¬ S.Tp j k 1 → S.Real j k 1) (hR2 : ¬ S.Tp j i 1 → S.Real j i 1) : False := by
  classical
  have hF := hg.full
  have hd : D3 k j i := h.rot'.jk
  -- the two corners in the plane (k,j)
  obtain ⟨s1, -, -⟩ := C_of_Tp hd le_rfl (by
    have : S.n k j 2 ≤ S.n k j 1 := S.ln_anti hd (by omega) le_rfl
    omega) hT1
  obtain ⟨s2, s2j, s2k⟩ := C_of_Tp hd (by omega) (by omega) hT2
  have hlt : S.n k j 2 < S.n k j 1 := S.n_lt_of_Tp hd hT1 (by
    have : S.n k j 2 ≤ S.n k j 1 := S.ln_anti hd (by omega) le_rfl
    omega) (by omega)
  -- column heights
  have hcol3 : S.n j k (S.n k j 2 - 1) = 3 := by
    have := (C_line hd.ij s2).1
    rw [s2k, s2j] at this
    exact this
  have hcol2 : S.n j k (S.n k j 2) = 2 := by
    have a : 1 < S.ln j k (S.n k j 2) 0 := by
      rw [S.lt_ln hd.ij, ← pt_ij hd, ← S.lt_ln hd]
      exact hlt
    have b : ¬ 2 < S.ln j k (S.n k j 2) 0 := fun hc => by
      rw [S.lt_ln hd.ij, ← pt_ij hd, ← S.lt_ln hd] at hc
      exact lt_irrefl _ hc
    have : S.n j k (S.n k j 2) = S.ln j k (S.n k j 2) 0 := rfl
    omega
  set N := S.n j k 1 with hN
  have hN3 : 3 ≤ N := by
    have : S.n j k (S.n k j 2 - 1) ≤ S.n j k 1 := S.ln_anti hd.ij (by omega) le_rfl
    omega
  have hNax : N < S.ax j := by
    by_contra hge
    have : S.ax j - 1 < S.ln j k 1 0 := by
      have := hF.ax j
      have : S.ax j - 1 < S.n j k 1 := by omega
      exact this
    rw [S.lt_ln hd.ij] at this
    exact not_W_tip hd.ij (tau_mem htj) this
  have hn0 : S.n j k 0 = S.ax j := (S.ax_eq hd).symm
  -- two inner corners of level 0
  have q1 : S.IsQ k j i 0 (pt k j (S.n k j 2) 2 0) := by
    have := inner_step hd (x := S.n k j 2) (by rw [hcol3, hcol2]; omega) (by omega) (by omega)
      (by omega) (by omega)
    rwa [hcol2] at this
  have q2 : S.IsQ k j i 0 (pt k j 1 N 0) :=
    inner_step hd (x := 1) (by rw [Nat.sub_self, hn0]; omega) (by omega) (by omega)
      (by omega) (by omega)
  have hne12 : pt k j (S.n k j 2) 2 0 ≠ pt k j 1 N 0 := fun he => by
    have := congrFun he k
    rw [pt_i hd, pt_i hd] at this
    omega
  have three : ∀ r, S.IsQ k j i 0 r → r = pt k j (S.n k j 2) 2 0 ∨ r = pt k j 1 N 0 := by
    intro r hr
    by_contra hc
    push Not at hc
    have := hT.condQ hg hd 0 {r, pt k j (S.n k j 2) 2 0, pt k j 1 N 0} (fun u hu => by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hr
      · exact q1
      · exact q2)
    rw [card_insert_of_notMem (by simp [hc.1, hc.2]), card_insert_of_notMem (by simp [hne12]),
      card_singleton, hi] at this
    omega
  have hN' : N = 3 := by
    by_contra hne
    have hex : ∃ x, S.n j k x < N := ⟨S.n k j 2 - 1, by omega⟩
    set x0 := Nat.find hex with hx0
    have hx : S.n j k x0 < N := Nat.find_spec hex
    have hxle : x0 ≤ S.n k j 2 - 1 := Nat.find_min' hex (by omega)
    have hx2 : 2 ≤ x0 := by
      by_contra hc
      have : x0 = 0 ∨ x0 = 1 := by omega
      rcases this with h0 | h0
      · rw [h0, hn0] at hx; omega
      · rw [h0] at hx; omega
    have hprev : N ≤ S.n j k (x0 - 1) := by
      have := Nat.find_min hex (show x0 - 1 < Nat.find hex by omega)
      omega
    have h3 : 3 ≤ S.n j k x0 := by
      have : S.n j k (S.n k j 2 - 1) ≤ S.n j k x0 := S.ln_anti hd.ij hxle le_rfl
      omega
    have q3 := inner_step (S := S) hd (x := x0) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rcases three _ q3 with he | he
    · have := congrFun he j
      rw [pt_j hd, pt_j hd] at this
      omega
    · have := congrFun he k
      rw [pt_i hd, pt_i hd] at this
      omega
  -- level 1
  have h031 : pt k j 0 3 1 ∉ S.T := by
    intro hm
    have q3 : S.IsQ k j i 0 (pt k j 1 3 1) := by
      refine ⟨fun hc => ?_, Nat.zero_le _, by rw [pt_k hd]; omega, by rw [pt_i hd]; omega,
        by rw [pt_j hd]; omega, ?_, ?_⟩
      · have h1 : pt k j 1 3 0 ∈ S.T := S.mono hd hc le_rfl le_rfl (Nat.zero_le _)
        rw [pt_ij hd] at h1
        have : 3 < S.ln j k 1 0 := (S.lt_ln hd.ij).2 h1
        have : 3 < N := this
        omega
      · rw [pt_i hd, update_i hd]; exact hm
      · rw [pt_j hd, update_j hd]
        have e : pt i j 1 2 1 = pt k j 1 2 1 := by
          rw [pt_jk h, pt_ij h.jk, pt_jk h.rot']
        rw [← e]; exact h121
    rcases three _ q3 with he | he
    · have := congrFun he i
      rw [pt_k hd, pt_k hd] at this
      omega
    · have := congrFun he i
      rw [pt_k hd, pt_k hd] at this
      omega
  have hni : S.n j i 1 = 3 := by
    have a : 2 < S.ln j i 1 0 := by
      rw [S.lt_ln h.ij, ← pt_ij h]
      exact S.mono h h121 le_rfl le_rfl (Nat.zero_le _)
    have b : ¬ 3 < S.ln j i 1 0 := fun hc => by
      rw [S.lt_ln h.ij] at hc
      apply h031
      rw [pt_ij hd, pt_jk hd.ij]
      exact hc
    have : S.n j i 1 = S.ln j i 1 0 := rfl
    omega
  -- both lines are owned by (1,2,1)
  have big : ∀ {u : V}, u ≤ pt i j 1 2 1 → u ≠ pt i j 1 2 1 → u ∉ S.mx := by
    intro u hu hne hm
    exact hne ((S.mem_mx.1 hm).2 _ h121 hu).symm
  have nT1 : ¬ S.Tp j k 1 := by
    intro hc
    unfold Tp en at hc
    rw [← hN, hN'] at hc
    refine big ?_ ?_ hc
    · rw [le3 h, pt_i h, pt_j h, pt_k h, pt_k hd.ij, pt_i hd.ij, pt_j hd.ij]
      exact ⟨by omega, by omega, le_rfl⟩
    · intro he
      have := congrFun he i
      rw [pt_k hd.ij, pt_i h] at this
      omega
  have nT2 : ¬ S.Tp j i 1 := by
    intro hc
    unfold Tp en at hc
    rw [hni] at hc
    refine big ?_ ?_ hc
    · rw [le3 h, pt_i h, pt_j h, pt_k h, pt_j h.ij, pt_i h.ij, pt_k h.ij]
      exact ⟨le_rfl, by omega, by omega⟩
    · intro he
      have := congrFun he k
      rw [pt_k h.ij, pt_k h] at this
      omega
  obtain ⟨t, ht, htk, hto⟩ := hR1 nT1
  obtain ⟨s, hs, hsi, hso⟩ := hR2 nT2
  have t1 := S.owner_pos h.rot ht htk hto nT1
  have t2 := hto.spec
  have s3 := S.owner_pos h.ij hs hsi hso nT2
  have s4 := hso.spec
  rw [htk] at t2
  rw [hsi] at s4
  have etj : t j = 2 := by omega
  have esj : s j = 2 := by omega
  have et : t = pt i j 1 2 1 := by
    rcases hmi t ht (fun l => by
      rcases h.all l with rfl | rfl | rfl
      · exact t1
      · omega
      · omega) with h1 | h1
    · exact h1
    · rw [h1, pt_j h] at etj; omega
  have es : s = pt i j 1 2 1 := by
    rcases hmi s hs (fun l => by
      rcases h.all l with rfl | rfl | rfl
      · omega
      · omega
      · exact s3) with h1 | h1
    · exact h1
    · rw [h1, pt_j h] at esj; omega
  rw [et] at hto
  rw [es] at hso
  exact own_unique h.rot hto hso

/-- The special case of the class (1,b,c). -/
theorem Tile.specialB (hT : S.Tile p m) (hg : S.Pg) (h : D3 i j k) (hk : S.g k = 1)
    (hi : S.g i = 2) (hj : S.g j = 2) (hti : S.tau i = 1) (htj : S.tau j = 1)
    (h121 : pt i j 1 2 1 ∈ S.T) (h211 : pt i j 2 1 1 ∈ S.T)
    (hmi : ∀ t ∈ S.mx, (∀ l, 1 ≤ t l) → t = pt i j 1 2 1 ∨ t = pt i j 2 1 1)
    (hWi : S.W i j 2 ∧ S.W i k 2) (hWj : S.W j i 2 ∧ S.W j k 2) : 7 ≤ S.NRs i j k := by
  by_contra hlt
  have hF := hg.full
  have n1 := NR_nonneg (S := S) h
  have n2 := NR_nonneg (S := S) h.ij
  have n3 := NR_nonneg (S := S) h.jk
  have n4 := NR_nonneg (S := S) h.rot'
  have n5 := NR_nonneg (S := S) h.rot
  have n6 := NR_nonneg (S := S) h.rot.ij
  unfold NRs at hlt
  have ax2 : ∀ {a b c : Fin 3}, D3 a b c → S.W a b 2 → 2 < S.ax a := by
    intro a b c hd hW
    refine (S.lt_ax hd.ij).2 ?_
    have : pt a b 2 1 0 ∈ S.T := hW
    rw [pt_ij hd] at this
    exact S.mono hd.ij this (Nat.zero_le _) le_rfl le_rfl
  have ai1 : 1 ∈ S.As i := one_mem_As hF hF.ax i
  have aj1 : 1 ∈ S.As j := one_mem_As hF hF.ax j
  have ak1 : 1 ∈ S.As k := one_mem_As hF hF.ax k
  have ai2 : 2 ∈ S.As i := (mem_As_iff h.ij).2 ⟨⟨by omega, ax2 h hWi.1⟩, hWi.1, hWi.2⟩
  have aj2 : 2 ∈ S.As j := (mem_As_iff h).2 ⟨⟨by omega, ax2 h.ij hWj.1⟩, hWj.1, hWj.2⟩
  have rki : ∀ {c}, c ∈ S.As i → ¬ S.Tp k i c → S.Real k i c := by
    intro c hc ht
    by_contra hR
    have := NR_seven h.rot' hc ht hR
    linarith
  have rkj : ∀ {c}, c ∈ S.As j → ¬ S.Tp k j c → S.Real k j c := by
    intro c hc ht
    by_contra hR
    have := NR_seven h.rot.ij hc ht hR
    linarith
  have rjk : ∀ {c}, c ∈ S.As k → ¬ S.Tp j k c → S.Real j k c := by
    intro c hc ht
    by_contra hR
    have := NR_seven h.rot hc ht hR
    linarith
  have rji : ∀ {c}, c ∈ S.As i → ¬ S.Tp j i c → S.Real j i c := by
    intro c hc ht
    by_contra hR
    have := NR_seven h.ij hc ht hR
    linarith
  have rik : ∀ {c}, c ∈ S.As k → ¬ S.Tp i k c → S.Real i k c := by
    intro c hc ht
    by_contra hR
    have := NR_seven h.jk hc ht hR
    linarith
  have rij : ∀ {c}, c ∈ S.As j → ¬ S.Tp i j c → S.Real i j c := by
    intro c hc ht
    by_contra hR
    have := NR_seven h hc ht hR
    linarith
  -- owners of the lines of direction k
  have own_i : ∀ {c}, c ∈ S.As i → ¬ S.Tp k i c → S.Real k i c →
      ∃ t, S.Own t k i ∧ t i = c ∧ (t = pt i j 1 2 1 ∨ t = pt i j 2 1 1) := by
    rintro c hc hn ⟨t, ht, htc, ho⟩
    have h1 := S.owner_pos h.rot' ht htc ho hn
    have h2 := ho.spec
    have h3 := (two_le_n h.rot').2 ((mem_As_iff h.ij).1 hc).2.2
    rw [← htc] at h3
    refine ⟨t, ho, htc, hmi t ht fun l => ?_⟩
    rcases h.all l with rfl | rfl | rfl
    · exact h2.1
    · exact h1
    · omega
  have own_j : ∀ {c}, c ∈ S.As j → ¬ S.Tp k j c → S.Real k j c →
      ∃ t, S.Own t k j ∧ t j = c ∧ (t = pt i j 1 2 1 ∨ t = pt i j 2 1 1) := by
    rintro c hc hn ⟨t, ht, htc, ho⟩
    have h1 := S.owner_pos h.rot.ij ht htc ho hn
    have h2 := ho.spec
    have h3 := (two_le_n h.rot.ij).2 ((mem_As_iff h).1 hc).2.2
    rw [← htc] at h3
    refine ⟨t, ho, htc, hmi t ht fun l => ?_⟩
    rcases h.all l with rfl | rfl | rfl
    · exact h1
    · exact h2.1
    · omega
  have c1 : S.Tp k i 1 ∨ S.Tp k j 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨t, o1, e1, f1⟩ := own_i ai1 hc.1 (rki ai1 hc.1)
    obtain ⟨s, o2, e2, f2⟩ := own_j aj2 hc.2 (rkj aj2 hc.2)
    have et : t = pt i j 1 2 1 := by
      rcases f1 with f1 | f1
      · exact f1
      · rw [f1, pt_i h] at e1; omega
    have es : s = pt i j 1 2 1 := by
      rcases f2 with f2 | f2
      · exact f2
      · rw [f2, pt_j h] at e2; omega
    rw [et] at o1
    rw [es] at o2
    exact own_unique h.rot' o1 o2
  have c2 : S.Tp k i 2 ∨ S.Tp k j 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨t, o1, e1, f1⟩ := own_i ai2 hc.1 (rki ai2 hc.1)
    obtain ⟨s, o2, e2, f2⟩ := own_j aj1 hc.2 (rkj aj1 hc.2)
    have et : t = pt i j 2 1 1 := by
      rcases f1 with f1 | f1
      · rw [f1, pt_i h] at e1; omega
      · exact f1
    have es : s = pt i j 2 1 1 := by
      rcases f2 with f2 | f2
      · rw [f2, pt_j h] at e2; omega
      · exact f2
    rw [et] at o1
    rw [es] at o2
    exact own_unique h.rot' o1 o2
  have arc_i : ∀ {c}, c ∈ S.As i → S.Tp k i c → S.ArC k i j c := fun hc ht =>
    ⟨ht, (two_le_n h.rot').2 ((mem_As_iff h.ij).1 hc).2.2,
      (two_le_n h.ij).2 ((mem_As_iff h.ij).1 hc).2.1⟩
  have arc_j : ∀ {c}, c ∈ S.As j → S.Tp k j c → S.ArC k j i c := fun hc ht =>
    ⟨ht, (two_le_n h.rot.ij).2 ((mem_As_iff h).1 hc).2.2,
      (two_le_n h).2 ((mem_As_iff h).1 hc).2.1⟩
  have bi : ∀ {c}, ¬ S.Be i j c := fun hc => by have := hc.1; omega
  have bj : ∀ {c}, ¬ S.Be j i c := fun hc => by have := hc.1; omega
  have excl : ∀ {c c'}, c ∈ S.As i → c' ∈ S.As j → S.Tp k i c → S.Tp k j c' → False := by
    intro c c' hc hc' h1 h2
    exact alpha_unique h.rot' ((mem_As_iff h.ij).1 hc).1.1 ((mem_As_iff h).1 hc').1.1
      (arc_i hc h1) bi (arc_j hc' h2) bj
  have nk2 : ∀ {a : Fin 3}, a ≠ k → 2 ≤ S.n k a 1 := by
    intro a ha
    rcases h.all a with rfl | rfl | rfl
    · exact (two_le_n h.rot').2 (hF _ _ h.2.1)
    · exact (two_le_n h.rot.ij).2 (hF _ _ h.2.2)
    · exact absurd rfl ha
  rcases c1 with hA | hB
  · -- family (k,i)
    have hA2 : S.Tp k i 2 := by
      rcases c2 with h2 | h2
      · exact h2
      · exact absurd (excl ai1 aj1 hA h2) id
    have hlen := alpha_len h.rot' (arc_i ai2 hA2) bi
    have := nk2 (a := j) h.2.2
    refine hT.specialB_half hg h.ij hk hj hi hti (by rw [pt_ij h.ij]; exact h211) ?_ hA hA2
      (by omega) (rik ak1) (rij aj1)
    intro t ht hp
    rcases hmi t ht hp with h1 | h1
    · right; rw [h1, pt_ij h]
    · left; rw [h1, pt_ij h]
  · have hB1 : S.Tp k j 1 := by
      rcases c2 with h2 | h2
      · exact absurd (excl ai2 aj2 h2 hB) id
      · exact h2
    have hlen := alpha_len h.rot'.jk (arc_j aj2 hB) bj
    have := nk2 (a := i) h.2.1
    exact hT.specialB_half hg h hk hi hj htj h121 hmi hB1 hB (by omega) (rjk ak1) (rji ai1)

end Wilf.Stair
