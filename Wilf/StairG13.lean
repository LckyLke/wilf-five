module

public import Wilf.StairG12

/-!
# Theorem G: the class (1,1,c), conclusion from the facts about the two small axes
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3} {p : Fin 3 → ℕ} {m : ℕ}

/-- The facts about a small axis that the conclusion needs; `Z` is the total weight of its lines. -/
structure ZF (S : Stair) (i j k : Fin 3) (Z : ℤ) : Prop where
  z1 : ∀ y ∈ S.As j, S.Tp i j y → ∀ z, 1 ≤ z → z < S.g k → ¬ S.Tp i k z
  z2 : -2 ≤ Z
  z0 : S.sp i = 1 → 0 ≤ Z
  zN : S.DN i j k → 6 ≤ Z
  z3 : ¬ S.Tp i j 1 → ¬ S.Tp i k 1 → S.DN i j k → (∃ x ∈ S.Ns i, x + 1 < S.ax i) → 10 ≤ Z
  z5 : S.tau i = 0 → 12 ≤ S.tp i + Z

theorem ZF.low {Z : ℤ} (hz : ZF S i j k Z) : -2 + 2 * (S.sp i : ℤ) ≤ Z := by
  by_cases hs : S.sp i = 1
  · have := hz.z0 hs
    rw [hs]; push_cast; linarith
  · have : S.sp i = 0 := by
      have h1 : S.sp i ≤ 1 := by unfold sp; split <;> omega
      omega
    have := hz.z2
    rw [‹S.sp i = 0›]; push_cast; linarith

theorem sp_tau (hs : S.tau i = 0) : S.sp i = 0 := by
  unfold sp
  rw [ite_eq_right]
  rintro ⟨h1, -⟩
  omega

theorem sp_ax (hs : 4 ≤ S.ax i) : S.sp i = 0 := by
  unfold sp
  rw [ite_eq_right]
  rintro ⟨-, h1⟩
  omega

/-- The claim `y ≥ s` in the class (1,1,c), for maximal tips on the small axes. -/
theorem Cls11.main_tau (H : S.Cls11 i j k) (hT : S.Tile p m) {Zi Zj : ℤ} (hi : ZF S i j k Zi)
    (hj : ZF S j i k Zj) (hti : S.tau i = 1) (htj : S.tau j = 1)
    (hy : 2 + Zi + Zj + S.B3 i j k + Cls11.intw S k ≤ 2 * S.yy) :
    2 * ((S.sp i : ℤ) + S.sp j) - 1 ≤ 2 * S.yy := by
  classical
  have li := hi.low
  have lj := hj.low
  have si1 : (S.sp i : ℤ) ≤ 1 := by
    have : S.sp i ≤ 1 := by unfold sp; split <;> omega
    exact_mod_cast this
  have sj1 : (S.sp j : ℤ) ≤ 1 := by
    have : S.sp j ≤ 1 := by unfold sp; split <;> omega
    exact_mod_cast this
  have hgk := H.gk
  by_cases hL : pt i j 1 1 (S.g k - 1) ∈ S.mx
  swap
  · -- M1
    obtain ⟨h21, hint⟩ := H.not_L1 hL
    have hB : 1 ≤ S.B3 i j k := by
      by_cases htk : S.tau k = 1
      · refine hT.B3_b H htk ?_
        rcases h21 with h | h
        · left; exact S.mono H.h h le_rfl (Nat.zero_le _) le_rfl
        · right; exact S.mono H.h h (Nat.zero_le _) le_rfl le_rfl
      · have := hT.B3_0 H (by have := tau_le (S := S) k; omega)
        linarith
    linarith
  · have hint := H.int_L1 hL
    have hBge : -4 ≤ S.B3 i j k := by
      by_cases htk : S.tau k = 1
      · exact hT.B3_a H htk
      · have := hT.B3_0 H (by have := tau_le (S := S) k; omega)
        linarith
    rcases Nat.lt_or_ge (Cls11.ex S i j).card 2 with hlt | hge
    swap
    · have : (2 : ℤ) ≤ (Cls11.ex S i j).card := by exact_mod_cast hge
      linarith
    · rcases Nat.lt_or_ge (Cls11.ex S i j).card 1 with h0 | h1
      · -- M4
        have hex : Cls11.ex S i j = ∅ := card_eq_zero.1 (by omega)
        have hexs : Cls11.ex S j i = ∅ := by
          have : Cls11.ex S j i = Cls11.ex S i j := by
            unfold Cls11.ex
            exact filter_congr fun u _ => by rw [and_comm]
          rw [this, hex]
        have hA := H.As_one hex
        have hAj := H.symm.As_one hexs
        rw [hex, card_empty] at hint
        push_cast at hint
        by_cases htk : S.tau k = 1
        · by_cases hc3 : 3 ≤ S.g k
          · have n1 := hi.zN (H.DN_M4 hT hex htk (Or.inl hc3) hi.z1)
            have n2 := hj.zN (H.symm.DN_M4 hT hexs htk (Or.inl hc3) hj.z1)
            linarith
          · have hc2 : S.g k = 2 := by omega
            have hB4i := hT.not_Tp_low H htk
            have hB4j := hT.not_Tp_low H.symm htk
            have hg1 : S.g k - 1 = 1 := by omega
            rw [hg1] at hB4i hB4j
            by_cases hT1 : S.Tp i j 1
            · have hT2 : ¬ S.Tp j i 1 := fun hc => H.not_both hT hc2 hti htj ⟨hT1, hc⟩
              have hd := H.symm.DN_M4 hT hexs htk (Or.inr hT2) hj.z1
              have h4 := H.symm.ax_four hT hc2 hti htk hexs hT1
              have hN : ∃ x ∈ S.Ns j, x + 1 < S.ax j := by
                refine ⟨2, (mem_Ns_iff H.h).2 ⟨⟨by omega, by omega⟩, fun hc => ?_⟩, by omega⟩
                have : 2 ∈ S.As j := (mem_As_iff H.h).2 ⟨⟨by omega, by omega⟩, hc⟩
                rw [hAj, mem_singleton] at this
                omega
              have := hj.z3 hT2 hB4j hd hN
              have e := sp_ax h4
              rw [e]
              push_cast
              linarith
            · have hd := H.DN_M4 hT hex htk (Or.inr hT1) hi.z1
              by_cases hT2 : S.Tp j i 1
              · have h4 := H.ax_four hT hc2 htj htk hex hT2
                have hN : ∃ x ∈ S.Ns i, x + 1 < S.ax i := by
                  refine ⟨2, (mem_Ns_iff H.h.ij).2 ⟨⟨by omega, by omega⟩, fun hc => ?_⟩, by omega⟩
                  have : 2 ∈ S.As i := (mem_As_iff H.h.ij).2 ⟨⟨by omega, by omega⟩, hc⟩
                  rw [hA, mem_singleton] at this
                  omega
                have := hi.z3 hT1 hB4i hd hN
                have e := sp_ax h4
                rw [e]
                push_cast
                linarith
              · have hd2 := H.symm.DN_M4 hT hexs htk (Or.inr hT2) hj.z1
                have n1 := hi.zN hd
                have n2 := hj.zN hd2
                linarith
        · have := hT.B3_01 H (by have := tau_le (S := S) k; omega) hA hAj
          linarith
      · -- M2, M3
        have he1 : (Cls11.ex S i j).card = 1 := by omega
        rw [he1] at hint
        push_cast at hint
        obtain ⟨hc3, u, hu, hex, hcase⟩ := H.one_extra hL he1
        by_cases htk : S.tau k = 1
        · by_cases hM : pt i j 1 0 (S.g k) ∈ S.mx ∧ pt i j 0 1 (S.g k) ∈ S.mx
          · have hor : S.DN i j k ∨ S.DN j i k := by
              rcases hcase with rfl | rfl
              · exact H.DN_M3 hT hu hex hc3 hti htj htk hj.z1
              · rw [pt_ij H.h] at hu hex
                have hexs : Cls11.ex S j i = {pt j i 2 1 1} := by
                  rw [← hex]
                  unfold Cls11.ex
                  exact filter_congr fun u _ => by rw [and_comm]
                exact (H.symm.DN_M3 hT hu hexs hc3 htj hti htk hi.z1).symm
            rcases hor with hd | hd
            · have := hi.zN hd
              linarith
            · have := hj.zN hd
              linarith
          · have := hT.B3_c H htk hM
            linarith
        · have := hT.B3_0 H (by have := tau_le (S := S) k; omega)
          linarith

/-- The claim `y ≥ s` in the class (1,1,c). -/
theorem Cls11.main (H : S.Cls11 i j k) (hT : S.Tile p m) {Zi Zj : ℤ} (hi : ZF S i j k Zi)
    (hj : ZF S j i k Zj)
    (hy : -6 + (S.tp i + Zi) + (S.tp j + Zj) + S.B3 i j k + Cls11.intw S k ≤ 2 * S.yy) :
    2 * ((S.sp i : ℤ) + S.sp j) - 1 ≤ 2 * S.yy := by
  have hF := H.full
  have li := hi.low
  have lj := hj.low
  have hBge : -4 ≤ S.B3 i j k := by
    by_cases htk : S.tau k = 1
    · exact hT.B3_a H htk
    · have := hT.B3_0 H (by have := tau_le (S := S) k; omega)
      linarith
  have hint : -4 ≤ Cls11.intw S k := by
    by_cases hL : pt i j 1 1 (S.g k - 1) ∈ S.mx
    · have := H.int_L1 hL
      have h0 : (0 : ℤ) ≤ (Cls11.ex S i j).card := Int.natCast_nonneg _
      linarith
    · have := (H.not_L1 hL).2
      linarith
  rcases tp_cases hF.ax i with ⟨ti, vi⟩ | ⟨ti, -, vi⟩
  · rcases tp_cases hF.ax j with ⟨tj, vj⟩ | ⟨tj, -, vj⟩
    · rw [vi, vj] at hy
      exact H.main_tau hT hi hj ti tj (by linarith)
    · have := hj.z5 tj
      rw [sp_tau tj]
      rw [vi] at hy
      push_cast
      linarith
  · have h1 := hi.z5 ti
    rw [sp_tau ti]
    rcases tp_cases hF.ax j with ⟨tj, vj⟩ | ⟨tj, -, vj⟩
    · rw [vj] at hy
      push_cast
      linarith
    · rw [sp_tau tj]
      have := hj.z5 tj
      push_cast
      linarith

/-- **Class (1,1,c).** -/
theorem Cls11.class_11c (H : S.Cls11 i j k) (hT : S.Tile p m) {Zi Zj : ℤ} (hi : ZF S i j k Zi)
    (hj : ZF S j i k Zj)
    (hy : -6 + (S.tp i + Zi) + (S.tp j + Zj) + S.B3 i j k + Cls11.intw S k ≤ 2 * S.yy)
    (hm13 : 13 ≤ S.T.card) : S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have hF := H.full
  have hmain := H.main hT hi hj hy
  have sk : S.sp k = 0 := sp_zero H.pg H.h.rot' H.gk
  have h1 : ∀ a, S.sp a ≤ 1 := fun a => by unfold sp; split <;> omega
  have hsum : ∑ l, S.sp l = S.sp i + S.sp j := by rw [sum3 H.h, sk]; omega
  refine final_s hF hm13 (s := S.sp i + S.sp j) ?_ (by have := h1 i; have := h1 j; omega) ?_
  · have := card_le_Kv6 hF fun {a b c} hd => by
      rw [pt_one hd, ← pt_one H.h]
      exact H.p11 (by have := H.gk; omega)
    rw [hsum] at this
    exact this
  · push_cast
    omega

end Wilf.Stair
