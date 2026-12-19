module

public import Wilf.Nog6

/-!
# Staircases without a full-support minimal non-member: the theorem
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

open Wilf.Nog

variable {S : Stair} {i j k : Fin 3}

/-! ### Case (ii): all planes are non-trivial -/

theorem in1_sub (k : Fin 3) : S.in1 k = S.inn.filter fun u => u k = 1 := by
  unfold in1 inn
  rw [filter_filter]
  refine filter_congr fun u _ => ⟨fun ⟨h1, h2⟩ => ⟨fun l => ?_, h1⟩, fun ⟨h1, h2⟩ =>
    ⟨h2, fun l _ => h1 l⟩⟩
  by_cases hl : l = k
  · subst hl; omega
  · exact h2 l hl

theorem sum_one_point (P : Finset V) (a b : ℕ) (f : V → ℕ)
    (hf : ∀ u ∈ P, f u ≤ a + (if u = (fun _ => 1) then b else 0)) :
    ∑ u ∈ P, f u ≤ a * P.card + b := by
  classical
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_ite_eq' P (fun _ => 1) fun _ => b]
  split <;> omega

theorem eq_one {u : V} (h : D3 i j k) (hi : u i = 1) (hj : u j = 1) (hk : u k = 1) :
    u = fun _ => 1 := ext3 h hi hj hk

theorem eq_one_iff (h : D3 i j k) (u : V) :
    (u = fun _ => 1) ↔ (u i = 1 ∧ u j = 1 ∧ u k = 1) :=
  ⟨fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ => eq_one h a b c⟩

/-- `|N| ≤ 2I + 1`. -/
theorem card_in1_le (h : D3 i j k) :
    (S.in1 i).card + (S.in1 j).card + (S.in1 k).card ≤ 2 * S.inn.card + 1 := by
  classical
  rw [in1_sub, in1_sub, in1_sub, card_filter, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_one_point _ 2 1 _ fun u _ => ?_
  rw [if_congr (eq_one_iff h u) rfl rfl]
  by_cases hi : u i = 1 <;> by_cases hj : u j = 1 <;> by_cases hk : u k = 1 <;>
    simp [hi, hj, hk]

theorem NoG.As_le (hN : S.NoG) (hF : S.Full) (h : D3 i j k) :
    (S.As j).card ≤ (S.inn.filter fun u => u i = 1 ∧ u k = 1).card := by
  rw [← hN.card_Ls h (hF i k h.2.1)]
  refine card_le_card_of_injOn (fun c => pt i j 1 c 1) ?_ ?_
  · intro c hc
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hc)
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨h2, fun l => ?_⟩, pt_i h _ _ _, pt_k h _ _ _⟩)
    rcases h.all l with rfl | rfl | rfl
    · exact (pt_i h 1 c 1).ge
    · show 1 ≤ pt i l 1 c 1 l
      rw [pt_j h]; exact (mem_Ico.1 h1).1
    · exact (pt_k h 1 c 1).ge
  · intro c _ d _ he
    have := congrFun he j
    simpa only [pt_j h] using this

/-- `A ≤ I + 2`. -/
theorem NoG.card_As_le (hN : S.NoG) (hF : S.Full) (h : D3 i j k) :
    (S.As i).card + (S.As j).card + (S.As k).card ≤ S.inn.card + 2 := by
  classical
  have h1 := hN.As_le hF h
  have h2 := hN.As_le hF h.ij
  have h3 := hN.As_le hF h.jk
  have key : (S.inn.filter fun u => u j = 1 ∧ u k = 1).card
      + (S.inn.filter fun u => u i = 1 ∧ u k = 1).card
      + (S.inn.filter fun u => u i = 1 ∧ u j = 1).card ≤ 1 * S.inn.card + 2 := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_one_point _ 1 2 _ fun u _ => ?_
    rw [if_congr (eq_one_iff h u) rfl rfl]
    by_cases hi : u i = 1 <;> by_cases hj : u j = 1 <;> by_cases hk : u k = 1 <;>
      simp [hi, hj, hk]
  omega

theorem one_mem_As (hF : S.Full) (hax : ∀ l, 2 ≤ S.ax l) (i : Fin 3) : 1 ∈ S.As i :=
  mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, hax i⟩, fun l hl => hF i l hl.symm⟩

theorem NoG.inn_one (hN : S.NoG) (hF : S.Full) : pt 0 1 1 1 1 ∈ S.inn := by
  have h : D3 (0 : Fin 3) 1 2 := by unfold D3; decide
  refine mem_filter.2 ⟨hN.mem h (hF 0 1 h.1) (hF 0 2 h.2.1) (hF 1 2 h.2.2), fun l => ?_⟩
  rcases h.all l with rfl | rfl | rfl
  · exact (pt_i h 1 1 1).ge
  · exact (pt_j h 1 1 1).ge
  · exact (pt_k h 1 1 1).ge

theorem NoG.mi_pos (hN : S.NoG) (hF : S.Full) : 1 ≤ S.mi.card := by
  obtain ⟨t, ht, hmax⟩ := exists_max_image S.inn (fun u => ∑ l, u l) ⟨_, hN.inn_one hF⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  refine card_pos.2 ⟨t, mem_mi.2 ⟨S.mx_of_succ h1 fun l hl => ?_, h2⟩⟩
  have hin : Function.update t l (t l + 1) ∈ S.inn := by
    refine mem_filter.2 ⟨hl, fun q => ?_⟩
    by_cases hq : q = l
    · subst hq; rw [Function.update_self]; exact Nat.le_add_left _ _
    · rw [Function.update_of_ne hq]; exact h2 q
  have h3 : ∑ q, Function.update t l (t l + 1) q ≤ ∑ q, t q := hmax _ hin
  rw [sum_update_of_mem (mem_univ l)] at h3
  have h4 := add_sum_erase univ t (mem_univ l)
  rw [← sdiff_singleton_eq_erase] at h4
  omega

theorem e_one {x y : ℕ} (h : x = 0 ∨ y = 0) :
    (if 1 ≤ x then 1 else 0 : ℕ) + (if 1 ≤ y then 1 else 0) ≤ 1 := by
  split <;> split <;> omega

theorem e_pos {x y : ℕ} (h : 1 ≤ (if 1 ≤ x then 1 else 0 : ℕ) + (if 1 ≤ y then 1 else 0)) :
    1 ≤ x + y := by
  by_contra hc
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
  omega

theorem beta_e (t x y : ℕ) : (if 1 ≤ t ∧ 1 ≤ x + y then 1 else 0 : ℕ)
    ≤ (if 1 ≤ x then 1 else 0) + (if 1 ≤ y then 1 else 0) := by
  split <;> split <;> split <;> omega

theorem beta_t (t x y : ℕ) : (if 1 ≤ t ∧ 1 ≤ x + y then 1 else 0 : ℕ) ≤ t := by
  split <;> omega

theorem z_e {p q c x : ℕ} (h : x + p = c) :
    (if p + q < c then 1 else 0 : ℕ) ≤ (if 1 ≤ x then 1 else 0) := by
  split <;> split <;> omega

theorem z_e' {p q c x : ℕ} (h : x + q = c) :
    (if p + q < c then 1 else 0 : ℕ) ≤ (if 1 ≤ x then 1 else 0) := by
  split <;> split <;> omega

theorem z_c {p q c : ℕ} (h : p + q ≤ c) : p + q + (if p + q < c then 1 else 0 : ℕ) ≤ c := by
  split <;> omega

theorem asm1 {m Q F0 Ai Aj Ak Ri Rj Rk Ni Nj Nk II ai aj ak ti tj tk bi bj bk ki ji kj ij jk ik
    rpi rpj rpk npi npj npk ci cj ck di dj dk x1 x2 x3 x4 x5 x6 x7 x8 x9 y1 y2 y3 I M
    Asi Asj Ask in_i in_j in_k : ℕ}
    (hQ : Q = F0 + (Ai + Aj + Ak) + (Ri + Ni + (Rj + Nj) + (Rk + Nk)) + II)
    (hm : m = 1 + (ai + aj + ak) + (rpi + npi + (rpj + npj) + (rpk + npk)) + I)
    (a1 : 2 * ai ≤ Ai + 2 * ti + bi + ki + ji) (a2 : 2 * aj ≤ Aj + 2 * tj + bj + kj + ij)
    (a3 : 2 * ak ≤ Ak + 2 * tk + bk + jk + ik)
    (r1 : 2 * rpi ≤ Ri + 2 * ci + di) (r2 : 2 * rpj ≤ Rj + 2 * cj + dj)
    (r3 : 2 * rpk ≤ Rk + 2 * ck + dk)
    (t1 : 3 * npi ≤ Ni + (x1 + x2 + x3)) (t2 : 3 * npj ≤ Nj + (x4 + x5 + x6))
    (t3 : 3 * npk ≤ Nk + (x7 + x8 + x9)) (t0 : 3 * I ≤ II + (y1 + y2 + y3))
    (d1 : y1 + x1 + x4 + x7 + Asj + Ask ≤ in_j + in_k + kj + jk + 2 * M)
    (d2 : y2 + x5 + x2 + x8 + Asi + Ask ≤ in_i + in_k + ki + ik + 2 * M)
    (d3 : y3 + x9 + x3 + x6 + Asi + Asj ≤ in_i + in_j + ji + ij + 2 * M)
    (n1 : npi = in_i) (n2 : npj = in_j) (n3 : npk = in_k) :
    2 * m + I + 2 * (Asi + Asj + Ask) ≤ Q + 2 + 2 * (ti + tj + tk) + (bi + bj + bk)
      + 2 * ((ki + kj) + (ji + jk) + (ij + ik)) + 2 * (ci + cj + ck) + (di + dj + dk)
      + (in_i + in_j + in_k) + 6 * M := by
  subst n1 n2 n3
  linarith

theorem J_eq : S.J = C2 (S.Kv 1) + C2 (S.Kv 2) + C2 (S.Kv 3) + C2 (S.Kv 4) + C2 (S.Kv 5)
    + C2 (S.Kv 6) := by
  unfold J
  rw [sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num),
    sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num),
    sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num), Ico_self, sum_empty, zero_add]

theorem J_ge5 {K : ℕ} (h : ∀ v, v ≤ 5 → K ≤ S.Kv v) : 5 * C2 K ≤ S.J := by
  rw [J_eq]
  have q1 := C2_mono (h 1 (by omega))
  have q2 := C2_mono (h 2 (by omega))
  have q3 := C2_mono (h 3 (by omega))
  have q4 := C2_mono (h 4 (by omega))
  have q5 := C2_mono (h 5 (by omega))
  omega

theorem J_ge6 {K : ℕ} (h : ∀ v, v ≤ 5 → K ≤ S.Kv v) (h6 : K ≤ S.Kv 6) : 6 * C2 K ≤ S.J := by
  rw [J_eq]
  have q1 := C2_mono (h 1 (by omega))
  have q2 := C2_mono (h 2 (by omega))
  have q3 := C2_mono (h 3 (by omega))
  have q4 := C2_mono (h 4 (by omega))
  have q5 := C2_mono (h 5 (by omega))
  have q6 := C2_mono h6
  omega

theorem tip5 {A N a t v x y : ℕ} (hA : 1 ≤ A) (hs : A + N = a - 1) (hn : x + y + t ≤ N)
    (hv : v ≤ 5) : t = 0 ∨ v ≤ a + 2 := by omega

theorem tip6 {A N a t x y : ℕ} (hA : 1 ≤ A) (hs : A + N = a - 1) (hn : x + y + t ≤ N)
    (hx : 1 ≤ x + y) : t = 0 ∨ 6 ≤ a + 2 := by omega

theorem ite_tip {t v a : ℕ} (h : t = 0 ∨ v ≤ a) : t ≤ if v ≤ a then t else 0 := by
  split <;> omega

/-- In case (ii) all corners have multiplicity at least 6. -/
theorem NoG.C_six (hN : S.NoG) (hF : S.Full) (h : D3 i j k) {t : V} (ht : t ∈ S.C k) :
    6 ≤ mu t := by
  rw [mu_C h ht]
  have u1 := (mem_C.1 ht).2.2 i h.2.1
  have u2 := (mem_C.1 ht).2.2 j h.2.2
  have : 2 ≤ t i ∨ 2 ≤ t j := by
    rcases hN.cover h ht with hc | hc
    · left
      by_contra hlt
      have : t i = 1 := by omega
      rw [this] at hc
      exact hc (hF i k h.2.1)
    · right
      by_contra hlt
      have : t j = 1 := by omega
      rw [this] at hc
      exact hc (hF j k h.2.2)
  omega

theorem NoG.K_le (hN : S.NoG) (hF : S.Full) (hax : ∀ l, 2 ≤ S.ax l) (h : D3 i j k) {v : ℕ}
    (hv : v ≤ 6) (hi : S.tau i = 0 ∨ v ≤ S.ax i + 2) (hj : S.tau j = 0 ∨ v ≤ S.ax j + 2)
    (hk : S.tau k = 0 ∨ v ≤ S.ax k + 2) :
    S.tau i + S.tau j + S.tau k + ((S.C i).card + (S.C j).card + (S.C k).card) + S.mi.card
      ≤ S.Kv v := by
  have fC : ∀ {a b c : Fin 3}, D3 a b c →
      ((S.C c).filter fun t => v ≤ mu t).card = (S.C c).card := by
    intro a b c hab
    rw [filter_true_of_mem]
    intro t ht
    exact hv.trans (hN.C_six hF hab ht)
  have key := S.Kv_ge hax v
  rw [sum3 h fun l => if v ≤ S.ax l + 2 then S.tau l else 0,
    sum3 h fun k => ((S.C k).filter fun t => v ≤ mu t).card, fC h, fC h.jk,
    fC h.rot, card_mi_filter hv] at key
  refine le_trans ?_ key
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (ite_tip hi) (ite_tip hj)) (ite_tip hk)) _) _

/-- **Case (ii)**. -/
theorem NoG.main2 (hN : S.NoG) (hF : S.Full) (hax : ∀ l, 2 ≤ S.ax l) :
    S.T.card * (S.T.card - 1) ≤ (S.T.card + 1) * S.Qh + S.J := by
  obtain ⟨i, j, k, h⟩ : ∃ i j k : Fin 3, D3 i j k := ⟨0, 1, 2, by unfold D3; decide⟩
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
  have r_k := sum_Rp (S := S) k
  have sub : ∀ l, S.Np l ⊆ S.T := fun l u hu => (mem_filter.1 (mem_filter.1 hu).1).1
  have t_i := three_sum h (sub i)
  have t_j := three_sum h (sub j)
  have t_k := three_sum h (sub k)
  have t_0 := three_sum h (filter_subset _ _ : S.inn ⊆ S.T)
  obtain ⟨d1, d2⟩ := hN.direction hF h
  obtain ⟨d3, d4⟩ := hN.direction hF h.ij
  obtain ⟨d5, d6⟩ := hN.direction hF h.rot'
  have n_i := card_Np (S := S) i
  have n_j := card_Np (S := S) j
  have n_k := card_Np (S := S) k
  have s_i := S.card_As_add i
  have s_j := S.card_As_add j
  have s_k := S.card_As_add k
  have ns_i := card_Ns h (hax i)
  have ns_j := card_Ns h.ij (hax j)
  have ns_k := card_Ns h.rot' (hax k)
  have hA3i : 1 ≤ (S.As i).card := card_pos.2 ⟨_, one_mem_As hF hax i⟩
  have hA3j : 1 ≤ (S.As j).card := card_pos.2 ⟨_, one_mem_As hF hax j⟩
  have hA3k : 1 ≤ (S.As k).card := card_pos.2 ⟨_, one_mem_As hF hax k⟩
  -- planes
  have pk1 := plane_adj (S.card_Cc_add k i) (S.card_Cc_add k j) (hN.Cn_add h) (adj_le_C h)
    (hN.adj_le h)
  have pj1 := plane_adj (S.card_Cc_add j i) (S.card_Cc_add j k) (hN.Cn_add h.jk) (adj_le_C h.jk)
    (hN.adj_le h.jk)
  have pi1 := plane_adj (S.card_Cc_add i j) (S.card_Cc_add i k) (hN.Cn_add h.rot)
    (adj_le_C h.rot) (hN.adj_le h.rot)
  have pk2 := plane_free (S.card_Cc_add k i) (S.card_Cc_add k j) (hN.Cn_add h)
    (by rw [mul_comm (S.Cn k i).card]; exact card_Rp h)
  have pj2 := plane_free (S.card_Cc_add j i) (S.card_Cc_add j k) (hN.Cn_add h.jk)
    (by rw [mul_comm (S.Cn j i).card]; exact card_Rp h.jk)
  have pi2 := plane_free (S.card_Cc_add i j) (S.card_Cc_add i k) (hN.Cn_add h.rot)
    (by rw [mul_comm (S.Cn i j).card]; exact card_Rp h.rot)
  have cnk := hN.Cn_add h
  have cnj := hN.Cn_add h.jk
  have cni := hN.Cn_add h.rot
  have ck1 := S.card_Cc_add k i
  have ck2 := S.card_Cc_add k j
  have cj1 := S.card_Cc_add j i
  have cj2 := S.card_Cc_add j k
  have ci1 := S.card_Cc_add i j
  have ci2 := S.card_Cc_add i k
  have o_i := one_of_two (S := S) h
  have o_j := one_of_two (S := S) h.ij
  have o_k := one_of_two (S := S) h.rot'
  have hI : 1 ≤ S.inn.card := card_pos.2 ⟨_, hN.inn_one hF⟩
  have hM := hN.mi_pos hF
  have hN7 := card_in1_le (S := S) h
  have hA8 := hN.card_As_le hF h
  have tli := tau_le (S := S) i
  have tlj := tau_le (S := S) j
  have tlk := tau_le (S := S) k
  set K := S.tau i + S.tau j + S.tau k + ((S.C i).card + (S.C j).card + (S.C k).card) + S.mi.card
    with hK
  have k5 : ∀ v, v ≤ 5 → K ≤ S.Kv v := fun v hv =>
    hN.K_le hF hax h (v := v) (by omega) (tip5 hA3i s_i ns_i hv) (tip5 hA3j s_j ns_j hv)
      (tip5 hA3k s_k ns_k hv)
  have hJ5 : 5 * C2 K ≤ S.J := J_ge5 k5
  have e_i := e_one o_i
  have e_j := e_one o_j
  have e_k := e_one o_k
  refine case2 (asm1 hQ hcard a_i a_j a_k r_i r_j r_k t_i t_j t_k t_0 d2 d4 d6 n_i n_j n_k)
    (s := (if 1 ≤ (S.Cc k i).card then 1 else 0) + (if 1 ≤ (S.Cc k j).card then 1 else 0)
      + ((if 1 ≤ (S.Cc j i).card then 1 else 0) + (if 1 ≤ (S.Cc j k).card then 1 else 0))
      + ((if 1 ≤ (S.Cc i j).card then 1 else 0) + (if 1 ≤ (S.Cc i k).card then 1 else 0)))
    (z := (if (S.Cn k i).card + (S.Cn k j).card < (S.C k).card then 1 else 0)
      + (if (S.Cn j i).card + (S.Cn j k).card < (S.C j).card then 1 else 0)
      + (if (S.Cn i j).card + (S.Cn i k).card < (S.C i).card then 1 else 0))
    (SR := (S.Rp i).card + (S.Rp j).card + (S.Rp k).card)
    (SX := (S.Cc k i).card + (S.Cc k j).card + ((S.Cc j i).card + (S.Cc j k).card)
      + ((S.Cc i j).card + (S.Cc i k).card))
    (NS := (S.Ns i).card + (S.Ns j).card + (S.Ns k).card) (K := K)
    ?_ ?_ ?_ ?_ ?_ hN7 ?_ ?_ hM ?_ ?_ ?_ ?_ ?_ ?_ ?_ hI ?_ hJ5 ?_
  · linarith only [pk1, pj1, pi1]
  · linarith only [pk2, pj2, pi2]
  · linarith only [hcard, s_i, s_j, s_k, n_i, n_j, n_k]
  · linarith only [ns_i, ns_j, ns_k]
  · linarith only [d1, d3, d5]
  · linarith only [hA8]
  · linarith only [hA3i, hA3j, hA3k]
  · have := z_c cnk
    have := z_c cnj
    have := z_c cni
    linarith
  · linarith only [pk1, pj1, pi1, Nat.zero_le (S.Adj k).card, Nat.zero_le (S.Adj j).card,
      Nat.zero_le (S.Adj i).card]
  · linarith only [e_i, e_j, e_k]
  · linarith only [tli, tlj, tlk]
  · have q1 := beta_e (S.tau i) (S.Cc k i).card (S.Cc j i).card
    have q2 := beta_e (S.tau j) (S.Cc k j).card (S.Cc i j).card
    have q3 := beta_e (S.tau k) (S.Cc j k).card (S.Cc i k).card
    linarith only [q1, q2, q3]
  · have q1 := beta_t (S.tau i) (S.Cc k i).card (S.Cc j i).card
    have q2 := beta_t (S.tau j) (S.Cc k j).card (S.Cc i j).card
    have q3 := beta_t (S.tau k) (S.Cc j k).card (S.Cc i k).card
    linarith only [q1, q2, q3]
  · have w1 := z_e (q := (S.Cn k j).card) ck1
    have w2 := z_e' (p := (S.Cn k i).card) ck2
    have w3 := z_e (q := (S.Cn j k).card) cj1
    have w4 := z_e' (p := (S.Cn j i).card) cj2
    have w5 := z_e (q := (S.Cn i k).card) ci1
    have w6 := z_e' (p := (S.Cn i j).card) ci2
    linarith only [w1, w2, w3, w4, w5, w6]
  · exact le_of_eq (by rw [hK])
  · intro hs3
    have x_i := e_pos (x := (S.Cc k i).card) (y := (S.Cc j i).card) (by linarith only [hs3, e_j, e_k])
    have x_j := e_pos (x := (S.Cc k j).card) (y := (S.Cc i j).card) (by linarith only [hs3, e_i, e_k])
    have x_k := e_pos (x := (S.Cc j k).card) (y := (S.Cc i k).card) (by linarith only [hs3, e_i, e_j])
    exact J_ge6 k5 (hN.K_le hF hax h le_rfl (tip6 hA3i s_i ns_i x_i) (tip6 hA3j s_j ns_j x_j)
      (tip6 hA3k s_k ns_k x_k))

end Wilf.Stair
