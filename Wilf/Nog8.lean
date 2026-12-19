module

public import Wilf.Nog7

/-!
# Staircases without a full-support minimal non-member: case (i) and the final theorem
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3}

theorem no_ij (h : D3 i j k) (hW : ¬ S.W i j 1) {u : V} (hu : u ∈ S.T) (hi : 1 ≤ u i)
    (hj : 1 ≤ u j) : False := by
  rw [eq_pt h u] at hu
  exact hW (S.mono h hu hi hj (Nat.zero_le _))

theorem J_ge4 {K4 K5 K6 : ℕ} (h : ∀ v, v ≤ 4 → K4 ≤ S.Kv v) (h5 : K5 ≤ S.Kv 5)
    (h6 : K6 ≤ S.Kv 6) : 4 * C2 K4 + C2 K5 + C2 K6 ≤ S.J := by
  rw [J_eq]
  have q1 := C2_mono (h 1 (by omega))
  have q2 := C2_mono (h 2 (by omega))
  have q3 := C2_mono (h 3 (by omega))
  have q4 := C2_mono (h 4 (by omega))
  have q5 := C2_mono h5
  have q6 := C2_mono h6
  omega

theorem asm2 {m Q F0 Ai Aj Ak Ri Rj Rk Ni Nj Nk II ai aj ak ti tj tk bi bj bk ki ji kj ij jk ik
    rpi rpj rpk npi npj npk ci cj di dj I : ℕ}
    (hQ : Q = F0 + (Ai + Aj + Ak) + (Ri + Ni + (Rj + Nj) + (Rk + Nk)) + II)
    (hm : m = 1 + (ai + aj + ak) + (rpi + npi + (rpj + npj) + (rpk + npk)) + I)
    (a1 : 2 * ai ≤ Ai + 2 * ti + bi + ki + ji) (a2 : 2 * aj ≤ Aj + 2 * tj + bj + kj + ij)
    (a3 : 2 * ak ≤ Ak + 2 * tk + bk + jk + ik)
    (r1 : 2 * rpi ≤ Ri + 2 * ci + di) (r2 : 2 * rpj ≤ Rj + 2 * cj + dj)
    (n1 : npi = 0) (n2 : npj = 0) (n3 : npk = 0) (n4 : rpk = 0) (n5 : I = 0)
    (z1 : ki = 0) (z2 : kj = 0) (z3 : ji = 0) (z4 : ij = 0) :
    2 * m ≤ Q + 2 + 2 * (ti + tj + tk) + (bi + bj + bk) + (jk + ik) + 2 * cj + 2 * ci + dj + di := by
  subst n1 n2 n3 n4 n5 z1 z2 z3 z4
  linarith

theorem beta_min {t x : ℕ} : (if 1 ≤ t ∧ 1 ≤ x then 1 else 0 : ℕ) ≤ min t x := by
  split
  · rename_i h; exact le_min h.1 h.2
  · exact Nat.zero_le _

/-- **Case (i)**. -/
theorem NoG.main1 (_hN : S.NoG) (hax : ∀ l, 2 ≤ S.ax l) (h : D3 i j k) (hW : ¬ S.W i j 1)
    (hm13 : 13 ≤ S.T.card) : S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  have hT : ∀ {l u}, u ∈ S.pl l → u ∈ S.T := fun hu => (mem_filter.1 hu).1
  have hplk : S.pl k = ∅ := eq_empty_of_forall_notMem fun u hu =>
    no_ij h hW (hT hu) ((mem_filter.1 hu).2.2 i h.2.1) ((mem_filter.1 hu).2.2 j h.2.2)
  have hRk : (S.Rp k).card = 0 := by unfold Rp; rw [hplk]; rfl
  have hNk : (S.Np k).card = 0 := by unfold Np; rw [hplk]; rfl
  have hCk : S.C k = ∅ := by unfold C; rw [hplk]; rfl
  have hinn : S.inn.card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun u hu =>
    no_ij h hW (mem_filter.1 hu).1 ((mem_filter.1 hu).2 i) ((mem_filter.1 hu).2 j))
  have hNj : (S.Np j).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    refine no_ij h hW h2 ?_ ?_
    · rw [Function.update_of_ne h.1]; exact (mem_filter.1 h1).2.2 i h.1
    · rw [Function.update_self])
  have hNi : (S.Np i).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    refine no_ij h hW h2 ?_ ?_
    · rw [Function.update_self]
    · rw [Function.update_of_ne h.1.symm]; exact (mem_filter.1 h1).2.2 j h.1.symm)
  have hWji : ¬ S.W j i 1 := by
    unfold W; rw [← pt_ij h]; exact hW
  have hAi : (S.As i).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact hW (S.W_mono h.jk (mem_Ico.1 h1).1 (h2 j h.1.symm)))
  have hAj : (S.As j).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact hWji (S.W_mono h.rot (mem_Ico.1 h1).1 (h2 i h.1)))
  have zki : (S.Cn k i).card = 0 := by unfold Cn; rw [hCk]; rfl
  have zkj : (S.Cn k j).card = 0 := by unfold Cn; rw [hCk]; rfl
  have xki : (S.Cc k i).card = 0 := by unfold Cc; rw [hCk]; rfl
  have xkj : (S.Cc k j).card = 0 := by unfold Cc; rw [hCk]; rfl
  have zji : (S.Cn j i).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact hW (S.W_mono h.jk ((mem_C.1 h1).2.2 i h.1) h2))
  have zij : (S.Cn i j).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact hWji (S.W_mono h.rot ((mem_C.1 h1).2.2 j h.1.symm) h2))
  have pa : (S.Cn j k).card ≤ (S.As k).card := by
    refine card_le_card_of_injOn (fun t => t k) ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨C_lt_ax h.rot' h1, fun l hl => ?_⟩)
      rcases h.all l with rfl | rfl | rfl
      · exact W_of_C h.rot' h1
      · exact h2
      · exact absurd rfl hl
    · intro t ht s hs he
      exact C_inj h.rot' (mem_filter.1 (mem_coe.1 ht)).1 (mem_filter.1 (mem_coe.1 hs)).1 he
  have qa : (S.Cn i k).card ≤ (S.As k).card := by
    refine card_le_card_of_injOn (fun t => t k) ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨C_lt_ax h.rot'.jk h1, fun l hl => ?_⟩)
      rcases h.all l with rfl | rfl | rfl
      · exact h2
      · exact W_of_C h.rot'.jk h1
      · exact absurd rfl hl
    · intro t ht s hs he
      exact C_inj h.rot'.jk (mem_filter.1 (mem_coe.1 ht)).1 (mem_filter.1 (mem_coe.1 hs)).1 he
  -- the sum over all points
  have hQ : S.Qh = _ := S.sum_split S.F
  have hcard := S.card_T
  rw [sum3 h fun j => ∑ u ∈ S.axp j, S.F u, sum3 h fun k => ∑ u ∈ S.pl k, S.F u,
    S.sum_pl_split i, S.sum_pl_split j, S.sum_pl_split k] at hQ
  rw [sum3 h fun j => S.ax j - 1, sum3 h fun k => (S.pl k).card, ← S.card_Rp_add i,
    ← S.card_Rp_add j, ← S.card_Rp_add k] at hcard
  have a_i := sum_axis (S := S) h
  have a_j := sum_axis (S := S) h.ij
  have a_k := sum_axis (S := S) h.rot'
  have r_i := sum_Rp (S := S) i
  have r_j := sum_Rp (S := S) j
  have s_i := S.card_As_add i
  have s_j := S.card_As_add j
  have s_k := S.card_As_add k
  have ns_i := card_Ns h (hax i)
  have ns_j := card_Ns h.ij (hax j)
  have ns_k := card_Ns h.rot' (hax k)
  have cj1 := S.card_Cc_add j i
  have cj2 := S.card_Cc_add j k
  have ci1 := S.card_Cc_add i j
  have ci2 := S.card_Cc_add i k
  have hRj := card_Rp (S := S) h.jk
  have hRi := card_Rp (S := S) h.rot
  rw [zji, Nat.mul_zero] at hRj
  rw [zij, Nat.mul_zero] at hRi
  have hax_i := hax i
  have hax_j := hax j
  have hax_k := hax k
  have fC : ∀ {a b c : Fin 3}, D3 a b c → ∀ v, v ≤ 5 →
      ((S.C c).filter fun t => v ≤ mu t).card = (S.C c).card := by
    intro a b c hab v hv
    exact card_C_filter hab hv
  have kv : ∀ v, (if v ≤ S.ax i + 2 then S.tau i else 0)
      + (if v ≤ S.ax j + 2 then S.tau j else 0) + (if v ≤ S.ax k + 2 then S.tau k else 0)
      + (((S.C i).filter fun t => v ≤ mu t).card + ((S.C j).filter fun t => v ≤ mu t).card)
      ≤ S.Kv v := by
    intro v
    have key := S.Kv_ge hax v
    rw [sum3 h fun l => if v ≤ S.ax l + 2 then S.tau l else 0,
      sum3 h fun k => ((S.C k).filter fun t => v ≤ mu t).card] at key
    refine le_trans ?_ key
    rw [add_assoc _ _ (S.mi.filter fun t => v ≤ mu t).card]
    refine Nat.add_le_add_left ?_ _
    omega
  refine case1 (c := (S.C j).card) (d := (S.C i).card) (p := (S.Cn j k).card)
    (q := (S.Cn i k).card) (a := (S.As k).card) (Ni := (S.Ns i).card) (Nj := (S.Ns j).card)
    (Nk := (S.Ns k).card) (K4 := S.tau i + S.tau j + S.tau k + (S.C j).card + (S.C i).card)
    (K5 := (S.C j).card + (S.C i).card + (if 3 ≤ (S.Ns i).card + 1 then S.tau i else 0)
      + (if 3 ≤ (S.Ns j).card + 1 then S.tau j else 0)
      + (if 3 ≤ (S.As k).card + (S.Ns k).card + 1 then S.tau k else 0))
    (K6 := (if 2 ≤ (S.C j).card then (S.C j).card else 0)
      + (if 2 ≤ (S.C i).card then (S.C i).card else 0)
      + (if 4 ≤ (S.Ns i).card + 1 then S.tau i else 0)
      + (if 4 ≤ (S.Ns j).card + 1 then S.tau j else 0)
      + (if 4 ≤ (S.As k).card + (S.Ns k).card + 1 then S.tau k else 0))
    (asm2 hQ hcard a_i a_j a_k r_i r_j hNi hNj hNk hRk hinn zki zkj zji zij)
    (Ri := (S.Rp i).card) (Rj := (S.Rp j).card)
    ?_ (adj_le_C h.jk) (adj_le_C h.rot) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ pa qa
    (tau_le i) (tau_le j) (tau_le k) ?_ ?_ ?_ hm13 le_rfl le_rfl le_rfl (J_ge4 ?_ ?_ ?_)
  · clear kv fC a_i a_j a_k r_i r_j hQ
    omega
  · clear kv fC a_i a_j a_k r_i r_j hQ hcard
    omega
  · clear kv fC a_i a_j a_k r_i r_j hQ hcard
    omega
  · clear kv fC a_i a_j a_k r_i r_j hQ hcard
    omega
  · omega
  · omega
  · have := one_of_two (S := S) h.rot'
    clear kv fC a_i a_j a_k r_i r_j hQ hcard
    omega
  · rw [xki, Nat.zero_add]
    have : (S.Cc j i).card = (S.C j).card := by omega
    rw [this]
    exact beta_min
  · rw [xkj, Nat.zero_add]
    have : (S.Cc i j).card = (S.C i).card := by omega
    rw [this]
    exact beta_min
  · have e1 : (S.Cc j k).card = (S.C j).card - (S.Cn j k).card := by omega
    have e2 : (S.Cc i k).card = (S.C i).card - (S.Cn i k).card := by omega
    rw [e1, e2]
    exact beta_min
  · intro v hv
    refine le_trans ?_ (kv v)
    rw [fC h.rot v (by omega), fC h.jk v (by omega)]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    omega
  · refine le_trans ?_ (kv 5)
    rw [fC h.rot 5 le_rfl, fC h.jk 5 le_rfl]
    have e1 : (if 3 ≤ (S.Ns i).card + 1 then S.tau i else 0)
        = if 5 ≤ S.ax i + 2 then S.tau i else 0 := if_congr (by omega) rfl rfl
    have e2 : (if 3 ≤ (S.Ns j).card + 1 then S.tau j else 0)
        = if 5 ≤ S.ax j + 2 then S.tau j else 0 := if_congr (by omega) rfl rfl
    have e3 : (if 3 ≤ (S.As k).card + (S.Ns k).card + 1 then S.tau k else 0)
        = if 5 ≤ S.ax k + 2 then S.tau k else 0 := if_congr (by omega) rfl rfl
    rw [e1, e2, e3]
    generalize (if 5 ≤ S.ax i + 2 then S.tau i else 0) = y1
    generalize (if 5 ≤ S.ax j + 2 then S.tau j else 0) = y2
    generalize (if 5 ≤ S.ax k + 2 then S.tau k else 0) = y3
    linarith only []
  · refine le_trans ?_ (kv 6)
    have e1 : (if 4 ≤ (S.Ns i).card + 1 then S.tau i else 0)
        = if 6 ≤ S.ax i + 2 then S.tau i else 0 := if_congr (by omega) rfl rfl
    have e2 : (if 4 ≤ (S.Ns j).card + 1 then S.tau j else 0)
        = if 6 ≤ S.ax j + 2 then S.tau j else 0 := if_congr (by omega) rfl rfl
    have e3 : (if 4 ≤ (S.As k).card + (S.Ns k).card + 1 then S.tau k else 0)
        = if 6 ≤ S.ax k + 2 then S.tau k else 0 := if_congr (by omega) rfl rfl
    have f1 : (if 2 ≤ (S.C j).card then (S.C j).card else 0)
        ≤ ((S.C j).filter fun t => 6 ≤ mu t).card := by
      split
      · rename_i h2
        rw [filter_true_of_mem fun t ht => mu_C_six h.jk h2 ht]
      · exact Nat.zero_le _
    have f2 : (if 2 ≤ (S.C i).card then (S.C i).card else 0)
        ≤ ((S.C i).filter fun t => 6 ≤ mu t).card := by
      split
      · rename_i h2
        rw [filter_true_of_mem fun t ht => mu_C_six h.rot h2 ht]
      · exact Nat.zero_le _
    rw [e1, e2, e3]
    generalize (if 6 ≤ S.ax i + 2 then S.tau i else 0) = y1
    generalize (if 6 ≤ S.ax j + 2 then S.tau j else 0) = y2
    generalize (if 6 ≤ S.ax k + 2 then S.tau k else 0) = y3
    linarith only [f1, f2]

/-- **Theorem NoG**: the bound for every staircase with at least 13 points, without a
full-support minimal non-member. -/
theorem NoG.main (hN : S.NoG) (hax : ∀ l, 2 ≤ S.ax l) (hm13 : 13 ≤ S.T.card) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  by_cases hF : S.Full
  · exact hN.main2 hF hax
  · unfold Full at hF
    push Not at hF
    obtain ⟨i, j, hij, hW⟩ := hF
    obtain ⟨k, h⟩ : ∃ k, D3 i j k := by
      have key : ∀ i j : Fin 3, i ≠ j → ∃ k, D3 i j k := by unfold D3; decide
      exact key i j hij
    exact hN.main1 hax h hW hm13

end Wilf.Stair
