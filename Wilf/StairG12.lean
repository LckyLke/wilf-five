module

public import Wilf.StairG11

/-!
# Theorem G: the class (1,1,c), existence of lines that are not realized
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

/-- Some line of direction `i` through `y e_j` (A) or `z e_k`, `z < g_k`, is neither realized nor
ends in a maximal element. -/
def DN (S : Stair) (i j k : Fin 3) : Prop := (∃ y ∈ S.As j, ¬ S.Tp i j y ∧ ¬ S.Real i j y)
  ∨ ∃ z, 1 ≤ z ∧ z < S.g k ∧ ¬ S.Tp i k z ∧ ¬ S.Real i k z

theorem DN_not (hn : ¬ S.DN i j k) : (∀ y ∈ S.As j, ¬ S.Tp i j y → S.Real i j y)
    ∧ ∀ z, 1 ≤ z → z < S.g k → ¬ S.Tp i k z → S.Real i k z := by
  unfold DN at hn
  push Not at hn
  exact ⟨fun y hy hT => hn.1 y hy hT, fun z h1 h2 hT => hn.2 z h1 h2 hT⟩

/-- The length of a line through the first point of another axis, if the tip is maximal. -/
theorem n_lt_ax (hF : S.Full) (h : D3 i j k) (hti : S.tau i = 1) :
    S.n i j 1 < S.ax i := by
  by_contra hge
  have : S.ax i - 1 < S.ln i j 1 0 := by
    have := hF.ax i
    have : S.ax i - 1 < S.n i j 1 := by omega
    exact this
  rw [S.lt_ln h] at this
  exact not_W_tip h (tau_mem hti) this

namespace Cls11

variable (H : S.Cls11 i j k)
include H

theorem own_j {y : ℕ} (hy : y ∈ S.As j) (hT : ¬ S.Tp i j y) (hR : S.Real i j y) :
    ∃ t ∈ S.mx, S.Own t i j ∧ t j = y ∧ S.n i j y = t i + 1 ∧ ∀ l, 1 ≤ t l := by
  obtain ⟨t, ht, hty, ho⟩ := hR
  have h1 := S.owner_pos H.h ht hty ho hT
  have h2 := ho.spec
  have h3 := (two_le_n H.h).2 ((mem_As_iff H.h).1 hy).2.1
  rw [hty] at h2
  refine ⟨t, ht, ho, hty, h2.2, fun l => ?_⟩
  rcases H.h.all l with rfl | rfl | rfl
  · omega
  · omega
  · exact h1

theorem own_k {z : ℕ} (hz1 : 1 ≤ z) (hz : z < S.g k) (hT : ¬ S.Tp i k z) (hR : S.Real i k z) :
    ∃ t ∈ S.mx, S.Own t i k ∧ t k = z ∧ S.n i k z = t i + 1 ∧ ∀ l, 1 ≤ t l := by
  obtain ⟨t, ht, htz, ho⟩ := hR
  have h1 := S.owner_pos H.h.jk ht htz ho hT
  have h2 := ho.spec
  have h3 : 1 < S.n i k z := (H.nik_le z).2 (S.mono H.h (H.p11 hz) le_rfl (Nat.zero_le _) le_rfl)
  rw [htz] at h2
  refine ⟨t, ht, ho, htz, h2.2, fun l => ?_⟩
  rcases H.h.all l with rfl | rfl | rfl
  · omega
  · exact h1
  · omega

/-- Interior maximal elements of the form `(1,1,z)`. -/
theorem int_top {t : V} (ht : t ∈ S.mx) (hp : ∀ l, 1 ≤ t l) (hi : t i = 1) (hj : t j = 1) :
    t = pt i j 1 1 (S.g k - 1) := by
  have hin : t ∈ S.inn := mem_filter.2 ⟨(S.mem_mx.1 ht).1, hp⟩
  have hk := H.inn_lt hin
  have := H.gk
  refine ((S.mem_mx.1 ht).2 _ (H.p11 (by omega)) ((le3 H.h).2 ⟨?_, ?_, ?_⟩)).symm
  · rw [pt_i H.h, hi]
  · rw [pt_j H.h, hj]
  · rw [pt_k H.h]; omega

theorem int_cases {t : V} (ht : t ∈ S.mx) (hp : ∀ l, 1 ≤ t l) :
    t = pt i j 1 1 (S.g k - 1) ∨ t ∈ ex S i j := by
  by_cases hc : t i = 1 ∧ t j = 1
  · exact Or.inl (H.int_top ht hp hc.1 hc.2)
  · exact Or.inr (mem_filter.2 ⟨mem_filter.2 ⟨(S.mem_mx.1 ht).1, hp⟩, hc⟩)

theorem xi_ij {y : ℕ} (hy : y ∈ S.As j) : 2 ≤ S.xi i j y := by
  have h1 := (mem_inn3 H.symm.h).1 (H.symm.As_inn hy)
  have h2 := h1.1
  rw [← pt_ij H.h] at h2
  exact (S.lt_ln H.h).2 h2

/-- **M4**, the claim: an N line in `Dir_i`. -/
theorem DN_M4 (hT : S.Tile p m) (h0 : ex S i j = ∅)
    (htk : S.tau k = 1) (hc : 3 ≤ S.g k ∨ ¬ S.Tp i j 1)
    (hZ1 : ∀ y ∈ S.As j, S.Tp i j y → ∀ z, 1 ≤ z → z < S.g k → ¬ S.Tp i k z) : S.DN i j k := by
  by_contra hn
  obtain ⟨r1, r2⟩ := DN_not hn
  have hgk := H.gk
  have honly : ∀ t ∈ S.mx, (∀ l, 1 ≤ t l) → t = pt i j 1 1 (S.g k - 1) := by
    intro t ht hp
    rcases H.int_cases ht hp with h1 | h1
    · exact h1
    · rw [h0] at h1; exact absurd h1 (notMem_empty _)
  have hB4 := hT.not_Tp_low H htk
  obtain ⟨t, ht, ho, htk', -, hp⟩ := H.own_k (by omega) (by omega) hB4
    (r2 _ (by omega) (by omega) hB4)
  have et := honly t ht hp
  by_cases hTp : S.Tp i j 1
  · have h3 : 3 ≤ S.g k := by
      rcases hc with h | h
      · exact h
      · exact absurd hTp h
    have hn1 := hZ1 1 H.symm.one_mem_As hTp 1 le_rfl (by omega)
    obtain ⟨s, hs, -, hsk, -, hsp⟩ := H.own_k le_rfl (by omega) hn1 (r2 1 le_rfl (by omega) hn1)
    have es := honly s hs hsp
    rw [es, pt_k H.h] at hsk
    omega
  · obtain ⟨s, hs, hos, -, -, hsp⟩ := H.own_j H.symm.one_mem_As hTp (r1 1 H.symm.one_mem_As hTp)
    have es := honly s hs hsp
    rw [et] at ho
    rw [es] at hos
    exact own_unique H.h hos ho

theorem IsQ_swap {r : V} {z : ℕ} (hr : S.IsQ j i k z r) : S.IsQ i j k z r := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hr
  exact ⟨a, b, c, e, d, g, f⟩

/-- The corner at the end of a line with a maximal end. -/
theorem end_j (hTp : S.Tp i j 1) : S.en i j 1 ∈ S.C k ∧ S.en i j 1 j = 1
    ∧ S.en i j 1 i = S.n i j 1 - 1 ∧ S.xi i j 1 < S.n i j 1 := by
  have hn : 2 ≤ S.n i j 1 := (two_le_n H.h).2 (H.full j i H.h.1.symm)
  obtain ⟨a, b, c⟩ := C_of_Tp H.h le_rfl hn hTp
  exact ⟨a, b, c, S.xi_lt_of_Tp H.h (by omega) hTp⟩

/-- For `g_k = 2` not both first lines have maximal ends. -/
theorem not_both (hT : S.Tile p m) (hk2 : S.g k = 2) (hti : S.tau i = 1) (htj : S.tau j = 1) :
    ¬ (S.Tp i j 1 ∧ S.Tp j i 1) := by
  classical
  rintro ⟨hA, hB⟩
  have hF := H.full
  obtain ⟨a1, a2, a3, a4⟩ := H.end_j hA
  obtain ⟨b1, b2, b3, b4⟩ := H.symm.end_j hB
  have xa := H.xi_ij H.symm.one_mem_As
  have xb := H.symm.xi_ij H.one_mem_As
  have q1 := tip_step hF H.h hti (by rw [H.gi]; omega) H.gj (by omega)
  have q2 := H.IsQ_swap (tip_step hF H.h.ij htj (by rw [H.gj]; omega) H.gi (by omega))
  have hstep := corner_step H.h a1 b1 (by rw [a3, b2]; omega)
  rw [a2, b2] at hstep
  have q3 := inner_step (S := S) H.h (x := 1 + 1) hstep.2 (by omega) (by omega)
    (by rw [H.gi]; omega) (by rw [H.gj]; omega)
  have hc := hT.condQ H.pg H.h 0 {pt i j (S.n i j 1) 1 0, pt j i (S.n j i 1) 1 0,
      pt i j (1 + 1) (S.n j i (1 + 1)) 0} (fun r hr => by
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact q1
    · exact q2
    · exact q3)
  have n1 : pt i j (S.n i j 1) 1 0 ∉ ({pt j i (S.n j i 1) 1 0,
      pt i j (1 + 1) (S.n j i (1 + 1)) 0} : Finset V) := by
    rw [mem_insert, mem_singleton]
    rintro (he | he)
    · have := congrFun he j
      rw [pt_j H.h, pt_i H.h.ij] at this
      omega
    · have := congrFun he j
      rw [pt_j H.h, pt_j H.h] at this
      omega
  have n2 : pt j i (S.n j i 1) 1 0 ∉ ({pt i j (1 + 1) (S.n j i (1 + 1)) 0} : Finset V) := by
    rw [mem_singleton]
    intro he
    have := congrFun he i
    rw [pt_j H.h.ij, pt_i H.h] at this
    omega
  rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_singleton, hk2] at hc
  omega

/-- For `g_k = 2`, four inner corners in direction `i`. -/
theorem ax_four (hT : S.Tile p m) (hk2 : S.g k = 2) (htj : S.tau j = 1) (htk : S.tau k = 1)
    (h0 : ex S i j = ∅) (hB : S.Tp j i 1) : 4 ≤ S.ax i := by
  classical
  have hF := H.full
  obtain ⟨b1, b2, b3, b4⟩ := H.symm.end_j hB
  have xb := H.symm.xi_ij H.one_mem_As
  have hd := H.h.rot
  -- slice 0
  have l1 : S.n j k 1 < S.ax j := n_lt_ax hF hd htj
  have l2 : S.n k j 1 < S.ax k := n_lt_ax hF hd.ij htk
  have m1 : 2 ≤ S.n j k 1 := (two_le_n hd).2 (hF k j H.h.2.2.symm)
  have m2 : 2 ≤ S.n k j 1 := (two_le_n hd.ij).2 (hF j k H.h.2.2)
  have h12 : pt i j 1 2 0 ∈ S.T := by
    have : 2 < S.n j i 1 := by omega
    have : pt j i 2 1 0 ∈ S.T := (S.lt_ln H.h.ij).1 this
    rwa [pt_ij H.h.ij] at this
  have h121 : pt i j 1 2 1 ∉ S.T := by
    intro hm
    have : pt i j 1 2 1 ∈ ex S i j := mem_filter.2 ⟨(mem_inn3 H.h).2 ⟨hm, by omega, by omega,
      by omega⟩, fun hc => by rw [pt_j H.h] at hc; omega⟩
    rw [h0] at this
    exact absurd this (notMem_empty _)
  have hX := hT.pack hd {pt j k (S.n j k 1) 1 0, pt j k 1 (S.n k j 1) 0, pt j k 2 1 1, pt j k 1 2 1}
    (fun r hr => by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · refine ⟨fun hm => ?_, by rw [pt_i hd]; omega, by rw [pt_j hd], ?_, ?_⟩
        · have : S.n j k 1 < S.n j k 1 := (S.lt_ln hd).2 hm
          omega
        · rw [pt_i hd, update_i hd]
          exact (S.lt_ln hd).1 (show S.n j k 1 - 1 < S.n j k 1 by omega)
        · rw [pt_j hd, update_j hd]
          have := av_mem.2 l1
          rw [av_eq hd] at this
          exact this
      · refine ⟨fun hm => ?_, by rw [pt_i hd], by rw [pt_j hd]; omega, ?_, ?_⟩
        · rw [pt_ij hd] at hm
          have : S.n k j 1 < S.n k j 1 := (S.lt_ln hd.ij).2 hm
          omega
        · rw [pt_i hd, update_i hd]
          have := av_mem.2 l2
          rw [av_eq hd.ij, pt_ij hd.ij] at this
          exact this
        · rw [pt_j hd, update_j hd, pt_ij hd]
          exact (S.lt_ln hd.ij).1 (show S.n k j 1 - 1 < S.n k j 1 by omega)
      · have e : ∀ y z x, pt j k y z x = pt i j x y z := fun y z x => by
          rw [pt_jk H.h.rot, pt_ij H.h.ij]
        refine ⟨?_, by rw [pt_i hd]; omega, by rw [pt_j hd], ?_, ?_⟩
        · rw [e]; exact h121
        · rw [pt_i hd, update_i hd, e]; exact H.p11 (by omega)
        · rw [pt_j hd, update_j hd, e]; exact h12
      · have e : ∀ y z x, pt j k y z x = pt i j x y z := fun y z x => by
          rw [pt_jk H.h.rot, pt_ij H.h.ij]
        refine ⟨?_, by rw [pt_i hd], by rw [pt_j hd]; omega, ?_, ?_⟩
        · rw [e]; exact H.high le_rfl le_rfl (by omega)
        · rw [pt_i hd, update_i hd, e]
          have := H.p10
          rwa [hk2] at this
        · rw [pt_j hd, update_j hd, e]; exact H.p11 (by omega))
  have ne : ∀ {a b c a' b' c' : ℕ}, ¬ (a = a' ∧ b = b' ∧ c = c') → pt j k a b c ≠ pt j k a' b' c' := by
    intro a b c a' b' c' hne he
    apply hne
    refine ⟨?_, ?_, ?_⟩
    · have := congrFun he j; rwa [pt_i hd, pt_i hd] at this
    · have := congrFun he k; rwa [pt_j hd, pt_j hd] at this
    · have := congrFun he i; rwa [pt_k hd, pt_k hd] at this
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] at hX
  · exact hX
  · rw [mem_singleton]; exact ne (by omega)
  · rw [mem_insert, mem_singleton]
    rintro (he | he)
    · exact ne (by omega) he
    · exact ne (by omega) he
  · rw [mem_insert, mem_insert, mem_singleton]
    rintro (he | he | he)
    · exact ne (by omega) he
    · exact ne (by omega) he
    · exact ne (by omega) he

/-- **M3**: an N line in one of the two directions. -/
theorem DN_M3 (hT : S.Tile p m)
    (hu : pt i j 2 1 1 ∈ S.mx) (hex : ex S i j = {pt i j 2 1 1}) (hc3 : 3 ≤ S.g k)
    (hti : S.tau i = 1) (htj : S.tau j = 1) (htk : S.tau k = 1)
    (hZj : ∀ x ∈ S.As i, S.Tp j i x → ∀ z, 1 ≤ z → z < S.g k → ¬ S.Tp j k z) :
    S.DN i j k ∨ S.DN j i k := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨ri1, ri2⟩ := DN_not hn.1
  obtain ⟨rj1, rj2⟩ := DN_not hn.2
  have hF := H.full
  have hd := H.h
  have hcases : ∀ t ∈ S.mx, (∀ l, 1 ≤ t l) → t = pt i j 1 1 (S.g k - 1) ∨ t = pt i j 2 1 1 := by
    intro t ht hp
    rcases H.int_cases ht hp with h1 | h1
    · exact Or.inl h1
    · rw [hex] at h1; exact Or.inr (mem_singleton.1 h1)
  have huT := (S.mem_mx.1 hu).1
  have h2As : 2 ∈ S.As i := by
    refine (mem_As_iff hd.ij).2 ⟨⟨by omega, ?_⟩, ?_, ?_⟩
    · exact H.axi.2 (S.mono hd huT le_rfl (Nat.zero_le _) (Nat.zero_le _))
    · exact S.mono hd huT le_rfl le_rfl (Nat.zero_le _)
    · have : pt i j 2 0 1 ∈ S.T := S.mono hd huT le_rfl (Nat.zero_le _) le_rfl
      rw [← H.eik] at this
      exact this
  -- direction j
  have e0k : (pt i j 1 1 (S.g k - 1)) k = S.g k - 1 := pt_k hd _ _ _
  have euk : (pt i j 2 1 1) k = 1 := pt_k hd _ _ _
  have e0i : (pt i j 1 1 (S.g k - 1)) i = 1 := pt_i hd _ _ _
  have eui : (pt i j 2 1 1) i = 2 := pt_i hd _ _ _
  have e0j : (pt i j 1 1 (S.g k - 1)) j = 1 := pt_j hd _ _ _
  have euj : (pt i j 2 1 1) j = 1 := pt_j hd _ _ _
  have hB4j := hT.not_Tp_low H.symm htk
  obtain ⟨t, ht, ho, htk', -, hp⟩ := H.symm.own_k (by omega) (by omega) hB4j
    (rj2 _ (by omega) (by omega) hB4j)
  have et : t = pt i j 1 1 (S.g k - 1) := by
    rcases hcases t ht hp with h1 | h1
    · exact h1
    · rw [h1, euk] at htk'; omega
  rw [et] at ho
  have hTj1 : S.Tp j i 1 := by
    by_contra hT1
    obtain ⟨s, hs, hos, hsi, -, hsp⟩ := H.symm.own_j H.one_mem_As hT1 (rj1 1 H.one_mem_As hT1)
    have es : s = pt i j 1 1 (S.g k - 1) := by
      rcases hcases s hs hsp with h1 | h1
      · exact h1
      · rw [h1, eui] at hsi; omega
    rw [es] at hos
    exact own_unique hd.ij hos ho
  have hnk := hZj 1 H.one_mem_As hTj1
  obtain ⟨s, hs, hos, hsk, -, hsp⟩ := H.symm.own_k le_rfl (by omega) (hnk 1 le_rfl (by omega))
    (rj2 1 le_rfl (by omega) (hnk 1 le_rfl (by omega)))
  have es : s = pt i j 2 1 1 := by
    rcases hcases s hs hsp with h1 | h1
    · rw [h1, e0k] at hsk; omega
    · exact h1
  rw [es] at hos
  have hTj2 : S.Tp j i 2 := by
    by_contra hT2
    obtain ⟨r, hr, hor, hri, -, hrp⟩ := H.symm.own_j h2As hT2 (rj1 2 h2As hT2)
    have er : r = pt i j 2 1 1 := by
      rcases hcases r hr hrp with h1 | h1
      · rw [h1, e0i] at hri; omega
      · exact h1
    rw [er] at hor
    exact own_unique hd.ij hor hos
  have hgk3 : S.g k = 3 := by
    by_contra hne
    obtain ⟨r, hr, -, hrk, -, hrp⟩ := H.symm.own_k (z := 2) (by omega) (by omega)
      (hnk 2 (by omega) (by omega)) (rj2 2 (by omega) (by omega) (hnk 2 (by omega) (by omega)))
    rcases hcases r hr hrp with h1 | h1
    · rw [h1, e0k] at hrk; omega
    · rw [h1, euk] at hrk; omega
  -- the two corners
  obtain ⟨a1, a2, a3, a4⟩ := H.symm.end_j hTj1
  have xa := H.symm.xi_ij H.one_mem_As
  have xb := H.symm.xi_ij h2As
  have hn2 : 2 ≤ S.n j i 2 := (two_le_n hd.ij).2 ((mem_As_iff hd.ij).1 h2As).2.1
  obtain ⟨b1, b2, b3⟩ := C_of_Tp hd.ij (by omega) hn2 hTj2
  have b4 := S.xi_lt_of_Tp hd.ij (by omega) hTj2
  have hlt : S.n j i 2 < S.n j i 1 := S.n_lt_of_Tp hd.ij hTj1 (by omega) (by omega)
  -- level 0
  have q1 : S.IsQ i j k 0 (pt i j 1 (S.n j i 1) 0) := by
    have := H.IsQ_swap (tip_step hF hd.ij htj (by rw [H.gj]; omega) H.gi (by omega))
    rwa [pt_ij hd.ij] at this
  have q2 : S.IsQ i j k 0 (pt i j 2 (S.n j i 2) 0) :=
    inner_step (S := S) hd (x := 2) hlt (by omega) (by omega) (by rw [H.gi]; omega)
      (by rw [H.gj]; omega)
  have ne : ∀ {a b c a' b' c' : ℕ}, ¬ (a = a' ∧ b = b' ∧ c = c') → pt i j a b c ≠ pt i j a' b' c' := by
    intro a b c a' b' c' hne he
    apply hne
    refine ⟨?_, ?_, ?_⟩
    · have := congrFun he i; rwa [pt_i hd, pt_i hd] at this
    · have := congrFun he j; rwa [pt_j hd, pt_j hd] at this
    · have := congrFun he k; rwa [pt_k hd, pt_k hd] at this
  have four : ∀ {x y z x' y' z' : ℕ}, S.IsQ i j k 0 (pt i j x y z) → S.IsQ i j k 0 (pt i j x' y' z') →
      3 ≤ x → 3 ≤ x' → ¬ (x = x' ∧ y = y' ∧ z = z') → False := by
    intro x y z x' y' z' r1 r2 hx hx' hne
    have hc := hT.condQ H.pg hd 0 {pt i j 1 (S.n j i 1) 0, pt i j 2 (S.n j i 2) 0, pt i j x y z,
        pt i j x' y' z'} (fun r hr => by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact q1
      · exact q2
      · exact r1
      · exact r2)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton,
      hgk3] at hc
    · omega
    · rw [mem_singleton]; exact ne hne
    · rw [mem_insert, mem_singleton]
      rintro (he | he)
      · exact ne (by omega) he
      · exact ne (by omega) he
    · rw [mem_insert, mem_insert, mem_singleton]
      rintro (he | he | he)
      · exact ne (by omega) he
      · exact ne (by omega) he
      · exact ne (by omega) he
  -- direction i
  have hB4i := hT.not_Tp_low H htk
  obtain ⟨t', ht', ho', htk'', -, hp'⟩ := H.own_k (by omega) (by omega) hB4i
    (ri2 _ (by omega) (by omega) hB4i)
  have et' : t' = pt i j 1 1 (S.g k - 1) := by
    rcases hcases t' ht' hp' with h1 | h1
    · exact h1
    · rw [h1, euk] at htk''; omega
  rw [et'] at ho'
  have x31 : 3 ≤ S.xi i j 1 := (S.lt_ln hd).2 huT
  by_cases hTi : S.Tp i j 1
  · obtain ⟨c1, c2, c3, c4⟩ := H.end_j hTi
    have r1 := tip_step hF hd hti (by rw [H.gi]; omega) H.gj (by omega)
    have hst := corner_step hd c1 b1 (by rw [c3, b2]; omega)
    rw [c2, b2] at hst
    have r2 := inner_step (S := S) hd (x := 2 + 1) hst.2 (by omega) (by omega)
      (by rw [H.gi]; omega) (by rw [H.gj]; omega)
    exact four r1 r2 (by omega) (by omega) (by omega)
  · obtain ⟨r, hr, hor, hrj, hrn, hrp⟩ := H.own_j H.symm.one_mem_As hTi (ri1 1 H.symm.one_mem_As hTi)
    have er : r = pt i j 2 1 1 := by
      rcases hcases r hr hrp with h1 | h1
      · rw [h1] at hor
        exact absurd (own_unique hd hor ho') id
      · exact h1
    rw [er] at hor hrn
    rw [eui] at hrn
    have hTk1 : S.Tp i k 1 := by
      by_contra hT1
      obtain ⟨q, hq, hoq, hqk, -, hqp⟩ := H.own_k le_rfl (by omega) hT1 (ri2 1 le_rfl (by omega) hT1)
      rcases hcases q hq hqp with h1 | h1
      · rw [h1, e0k] at hqk; omega
      · rw [h1] at hoq
        exact own_unique hd hor hoq
    have n1 : 3 ≤ S.xi i k 1 := (H.xik_le 1).2 huT
    have n2 := S.xi_lt_of_Tp hd.jk (by
      have := S.xi_le_n hd.jk 1
      omega) hTk1
    have h301 : pt i j 3 0 1 ∈ S.T := (H.nik_le 1).1 (by omega)
    have h310 : pt i j 3 1 0 ∉ S.T := fun hm => by
      have : 3 < S.n i j 1 := (S.lt_ln hd).2 hm
      omega
    have r1 : S.IsQ i j k 0 (pt i j 3 1 0) := by
      refine ⟨h310, Nat.zero_le _, by rw [pt_k hd]; omega, by rw [pt_i hd, H.gi]; omega,
        by rw [pt_j hd, H.gj], ?_, ?_⟩
      · rw [pt_i hd, update_i hd]
        exact S.mono hd huT le_rfl le_rfl (Nat.zero_le _)
      · rw [pt_j hd, update_j hd]
        exact S.mono hd h301 le_rfl le_rfl (Nat.zero_le _)
    have r2 : S.IsQ i j k 0 (pt i j 3 1 1) := by
      refine ⟨fun hm => h310 (S.mono hd hm le_rfl le_rfl (Nat.zero_le _)), Nat.zero_le _,
        by rw [pt_k hd]; omega, by rw [pt_i hd, H.gi]; omega, by rw [pt_j hd, H.gj], ?_, ?_⟩
      · rw [pt_i hd, update_i hd]; exact huT
      · rw [pt_j hd, update_j hd]; exact h301
    exact four r1 r2 le_rfl le_rfl (by omega)

end Cls11

end Wilf.Stair
