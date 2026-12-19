module

public import Wilf.Nog5

/-!
# Staircases without a full-support minimal non-member: counting facts and case (i)
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf

namespace Nog

open Wilf.Stair (C2 C2_succ)

theorem tri (n : ℕ) : n * (n + 1) / 2 * 2 = n * n + n := by
  rw [Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd]; ring

theorem q5 (c : ℕ) : 5 * c ≤ c * c + 6 := by
  rcases Nat.lt_or_ge c 3 with h | h
  · interval_cases c <;> omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith

theorem q4 (c : ℕ) : 4 * c ≤ c * c + 4 := by
  rcases Nat.lt_or_ge c 2 with h | h
  · interval_cases c <;> omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith

/-- The base value of `m` in case (i). -/
def b1 (c d p q a ti tj tk : ℕ) : ℕ :=
  1 + a + c + d + (c - p) + (d - q) + (ti + tj + tk) + c * (c + 1) / 2 + d * (d + 1) / 2

theorem b1_le_m1 (c d p q a ti tj tk : ℕ) : b1 c d p q a ti tj tk ≤ m1 c d p q a ti tj tk :=
  le_max_right _ _

theorem core1 {c d p q a ti tj tk : ℕ} (hp : p ≤ c) (hq : q ≤ d) (hti : ti ≤ 1) (htj : tj ≤ 1)
    (htk : tk ≤ 1) (h : b1 c d p q a ti tj tk + 3 ≤ g1 c d p q ti tj tk) :
    4 + 2 * a + (c * c + c) + (d * d + d) ≤ 12 + 4 * p + 4 * q + 2 * (c - 1) + 2 * (d - 1) := by
  have tc := tri c
  have td := tri d
  have m1 : min ti c ≤ 1 := (min_le_left _ _).trans hti
  have m2 : min tj d ≤ 1 := (min_le_left _ _).trans htj
  have m3 : min tk ((c - p) + (d - q)) ≤ 1 := (min_le_left _ _).trans htk
  unfold b1 g1 at h
  generalize min ti c = x1 at *
  generalize min tj d = x2 at *
  generalize min tk ((c - p) + (d - q)) = x3 at *
  generalize c * (c + 1) / 2 = Tc at *
  generalize d * (d + 1) / 2 = Td at *
  generalize c * c = cc at *
  generalize d * d = dd at *
  omega

theorem core1c {c d p q a : ℕ} (hp : p ≤ c) (hq : q ≤ d) (hpa : p ≤ a) (hqa : q ≤ a)
    (h : 4 + 2 * a + (c * c + c) + (d * d + d) ≤ 12 + 4 * p + 4 * q + 2 * (c - 1) + 2 * (d - 1)) :
    c < 6 := by
  by_contra hc
  have h1 : 6 * c ≤ c * c := Nat.mul_le_mul_right _ (by omega)
  have h2 := q4 d
  generalize c * c = cc at *
  generalize d * d = dd at *
  omega

theorem core1a {c d p q a : ℕ} (hp : p ≤ c) (hq : q ≤ d)
    (h : 4 + 2 * a + (c * c + c) + (d * d + d) ≤ 12 + 4 * p + 4 * q + 2 * (c - 1) + 2 * (d - 1)) :
    a < 9 := by
  have h1 := q5 c
  have h2 := q5 d
  generalize c * c = cc at *
  generalize d * d = dd at *
  omega

theorem g1_le {c d p q a ti tj tk : ℕ} (hp : p ≤ c) (hq : q ≤ d) (hti : ti ≤ 1) (htj : tj ≤ 1)
    (htk : tk ≤ 1) : g1 c d p q ti tj tk ≤ 2 * b1 c d p q a ti tj tk + 3 := by
  have tc := tri c
  have td := tri d
  have hc := Nat.le_mul_self c
  have hd := Nat.le_mul_self d
  have m1 : min ti c ≤ 1 := (min_le_left _ _).trans hti
  have m2 : min tj d ≤ 1 := (min_le_left _ _).trans htj
  have m3 : min tk ((c - p) + (d - q)) ≤ 1 := (min_le_left _ _).trans htk
  unfold b1 g1
  generalize min ti c = x1 at *
  generalize min tj d = x2 at *
  generalize min tk ((c - p) + (d - q)) = x3 at *
  generalize c * (c + 1) / 2 = Tc at *
  generalize d * (d + 1) / 2 = Td at *
  generalize c * c = cc at *
  generalize d * d = dd at *
  omega

theorem cond_le {x y v t : ℕ} (h : x ≤ y) : cond (Nat.ble v x) t 0 ≤ if v ≤ y then t else 0 := by
  by_cases hv : v ≤ x
  · rw [ite_eq_left (hv.trans h)]
    cases Nat.ble v x <;> simp
  · have : Nat.ble v x = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact hv
    rw [this]; exact Nat.zero_le _

/-- **Case (i)**, the integer inequality. -/
theorem case1 {m Q c d p q a ti tj tk bi bj bk ec ed Ni Nj Nk Ri Rj J K4 K5 K6 : ℕ}
    (h1 : 2 * m ≤ Q + 2 + 2 * (ti + tj + tk) + (bi + bj + bk) + (p + q) + 2 * c + 2 * d + ec + ed)
    (hm : m = 1 + a + Ni + Nj + Nk + Rj + Ri) (hec : ec ≤ c - 1) (hed : ed ≤ d - 1)
    (hRj : c * c + c ≤ 2 * Rj) (hRi : d * d + d ≤ 2 * Ri) (hNi : c + ti ≤ Ni) (hNj : d + tj ≤ Nj)
    (hNk : (c - p) + (d - q) + tk ≤ Nk) (hp : p ≤ c) (hq : q ≤ d) (hpq : p = c ∨ q = d)
    (hpa : p ≤ a) (hqa : q ≤ a) (hti : ti ≤ 1) (htj : tj ≤ 1) (htk : tk ≤ 1) (hbi : bi ≤ min ti c)
    (hbj : bj ≤ min tj d) (hbk : bk ≤ min tk ((c - p) + (d - q))) (h13 : 13 ≤ m)
    (hK4 : ti + tj + tk + c + d ≤ K4)
    (hK5 : c + d + (if 3 ≤ Ni + 1 then ti else 0) + (if 3 ≤ Nj + 1 then tj else 0)
      + (if 3 ≤ a + Nk + 1 then tk else 0) ≤ K5)
    (hK6 : (if 2 ≤ c then c else 0) + (if 2 ≤ d then d else 0)
      + (if 4 ≤ Ni + 1 then ti else 0) + (if 4 ≤ Nj + 1 then tj else 0)
      + (if 4 ≤ a + Nk + 1 then tk else 0) ≤ K6)
    (hJ : 4 * C2 K4 + C2 K5 + C2 K6 ≤ J) : m * (m - 1) ≤ (m + 1) * Q + J := by
  have hg : 2 * m ≤ Q + g1 c d p q ti tj tk := by
    unfold g1
    generalize min ti c = x1 at *
    generalize min tj d = x2 at *
    generalize min tk ((c - p) + (d - q)) = x3 at *
    clear hm hRj hRi hNi hNj hNk hpq hpa hqa hti htj htk hK4 hK5 hK6 hJ
    omega
  by_cases hY : m ≤ Q + 2
  · refine finish0 hY ?_
    by_cases hk2 : 2 ≤ K4
    · left
      have : C2 2 ≤ C2 K4 := C2_mono hk2
      have e : C2 2 = 1 := by decide
      clear h1 hm hRj hRi hNi hNj hNk hpq hpa hqa hti htj htk hK4 hK5 hK6 hbi hbj hbk hg hY
      omega
    · right
      have x1 : min ti c ≤ ti := min_le_left _ _
      have x2 : min tj d ≤ tj := min_le_left _ _
      have x3 : min tk ((c - p) + (d - q)) ≤ tk := min_le_left _ _
      generalize min ti c = y1 at *
      generalize min tj d = y2 at *
      generalize min tk ((c - p) + (d - q)) = y3 at *
      clear hg hK5 hK6 hJ hRj hRi hm
      omega
  · obtain ⟨Y, hmY⟩ : ∃ Y, m = Q + 2 + Y := ⟨m - (Q + 2), by omega⟩
    have hY1 : 1 ≤ Y := by omega
    refine finish hmY ?_
    have hb1 := b1_le_m1 c d p q a ti tj tk
    have hmm : m1 c d p q a ti tj tk ≤ m := by
      refine max_le h13 ?_
      have tc := tri c
      have td := tri d
      clear h1 hg hK5 hK6 hJ hbi hbj hbk hb1
      generalize c * (c + 1) / 2 = Tc at *
      generalize d * (d + 1) / 2 = Td at *
      generalize c * c = cc at *
      generalize d * d = dd at *
      omega
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hmm
    have hgm : m1 c d p q a ti tj tk + 3 ≤ g1 c d p q ti tj tk := by
      clear h1 hm hRj hRi hNi hNj hNk hpq hpa hqa hti htj htk hK4 hK5 hK6 hJ hbi hbj hbk
      omega
    have hcore := core1 hp hq hti htj htk ((Nat.add_le_add_right hb1 3).trans hgm)
    have hc6 := core1c hp hq hpa hqa hcore
    have hd6 := core1c (c := d) (d := c) hq hp hqa hpa (by linarith)
    have ha9 := core1a hp hq hcore
    have key := chk1_spec hc6 hd6 hp hq ha9 hpq hpa hqa (Nat.lt_succ_of_le hti)
      (Nat.lt_succ_of_le htj) (Nat.lt_succ_of_le htk) hgm
    have k4 : C2 (ti + tj + tk + c + d) ≤ C2 K4 := C2_mono hK4
    have k5' : C2 (k5 c d p q a ti tj tk) ≤ C2 K5 := by
      refine C2_mono (le_trans ?_ hK5)
      unfold k5
      have x1 := cond_le (v := 3) (t := ti) (Nat.add_le_add_right hNi 1)
      have x2 := cond_le (v := 3) (t := tj) (Nat.add_le_add_right hNj 1)
      have x3 := cond_le (v := 3) (t := tk) (show a + (c - p) + (d - q) + tk + 1 ≤ a + Nk + 1 by
        omega)
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left x1 _) x2) x3
    have k6' : C2 (k6 c d p q a ti tj tk) ≤ C2 K6 := by
      refine C2_mono (le_trans ?_ hK6)
      unfold k6
      have x1 := cond_le (v := 4) (t := ti) (Nat.add_le_add_right hNi 1)
      have x2 := cond_le (v := 4) (t := tj) (Nat.add_le_add_right hNj 1)
      have x3 := cond_le (v := 4) (t := tk) (show a + (c - p) + (d - q) + tk + 1 ≤ a + Nk + 1 by
        omega)
      have y1 := cond_le (v := 2) (t := c) (le_refl c)
      have y2 := cond_le (v := 2) (t := d) (le_refl d)
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add y1 y2) x1) x2) x3
    rw [mul_pred, mul_pred, mul_pred] at key
    have hle := g1_le (a := a) hp hq hti htj htk
    generalize g1 c d p q ti tj tk = G at *
    generalize m1 c d p q a ti tj tk = mm at *
    generalize b1 c d p q a ti tj tk = bb at *
    generalize C2 (k5 c d p q a ti tj tk) = c5 at *
    generalize C2 (k6 c d p q a ti tj tk) = c6 at *
    generalize C2 (ti + tj + tk + c + d) = c4 at *
    clear h1 hm hRj hRi hNi hNj hNk hpq hpa hqa hti htj htk hK4 hK5 hK6 hbi hbj hbk hcore hc6 hd6
      ha9 hec hed
    have hs := shift (m := m) (mm := mm) (v := v) (Y := Y) (Z := G - (mm + 2)) hv (by omega)
      (by omega)
    omega

end Nog

namespace Stair

variable {S : Stair} {i j k : Fin 3}

theorem NoG.Cn_add (hN : S.NoG) (h : D3 i j k) :
    (S.Cn k i).card + (S.Cn k j).card ≤ (S.C k).card := by
  classical
  have hdis : Disjoint (S.Cn k i) (S.Cn k j) := by
    rw [disjoint_left]
    intro t ht hs
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    rcases hN.cover h h1 with hc | hc
    · exact hc h2
    · exact hc (mem_filter.1 hs).2
  rw [← card_union_of_disjoint hdis]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem tau_le (i : Fin 3) : S.tau i ≤ 1 := by unfold tau; split <;> omega

theorem mu_C (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : mu t = t i + t j + 3 := by
  rw [mu_eq h, (mem_C.1 ht).2.1]; omega

theorem mu_C_five (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : 5 ≤ mu t := by
  rw [mu_C h ht]
  have h1 := (mem_C.1 ht).2.2 i h.2.1
  have h2 := (mem_C.1 ht).2.2 j h.2.2
  omega

/-- Two corners in one plane: all have multiplicity at least 6. -/
theorem mu_C_six (h : D3 i j k) (hc : 2 ≤ (S.C k).card) {t : V} (ht : t ∈ S.C k) : 6 ≤ mu t := by
  by_contra hlt
  have h5 := mu_C h ht
  have h1 := (mem_C.1 ht).2.2 i h.2.1
  have h2 := (mem_C.1 ht).2.2 j h.2.2
  obtain ⟨s, hs, hne⟩ := exists_mem_ne hc t
  have s1 := (mem_C.1 hs).2.2 i h.2.1
  have s2 := (mem_C.1 hs).2.2 j h.2.2
  apply hne
  exact (S.mem_mx.1 (mem_C.1 ht).1).2 s (S.mem_mx.1 (mem_C.1 hs).1).1
    ((le3 h).2 ⟨by omega, by omega, by rw [(mem_C.1 ht).2.1]; exact Nat.zero_le _⟩)

theorem card_C_filter (h : D3 i j k) {v : ℕ} (hv : v ≤ 5) :
    ((S.C k).filter fun t => v ≤ mu t).card = (S.C k).card := by
  rw [filter_true_of_mem]
  intro t ht
  have := mu_C_five h ht
  omega

theorem mi_mu {t : V} (ht : t ∈ S.mi) : 6 ≤ mu t := by
  have h1 := (mem_mi.1 ht).2
  rw [mu_eq (d3c 0)]
  have a := h1 0
  have b := h1 (0 + 1)
  have c := h1 (0 + 2)
  omega

theorem card_mi_filter {v : ℕ} (hv : v ≤ 6) : (S.mi.filter fun t => v ≤ mu t).card = S.mi.card := by
  rw [filter_true_of_mem]
  intro t ht
  have := mi_mu ht
  omega

theorem sum_gd (h : D3 i j k) (X : Finset V) : ∑ u ∈ X, S.gd u
    = (X.filter fun u => S.tv i u ∈ S.mx).card + (X.filter fun u => S.tv j u ∈ S.mx).card
      + (X.filter fun u => S.tv k u ∈ S.mx).card := by
  rw [sum_congr rfl fun u _ => S.gd_eq h u, sum_add_distrib, sum_add_distrib, card_filter,
    card_filter, card_filter]

theorem three_sum (h : D3 i j k) {X : Finset V} (hX : X ⊆ S.T) : 3 * X.card ≤ ∑ u ∈ X, S.F u
    + ((X.filter fun u => S.tv i u ∈ S.mx).card + (X.filter fun u => S.tv j u ∈ S.mx).card
      + (X.filter fun u => S.tv k u ∈ S.mx).card) := by
  rw [← sum_gd h, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun u hu => S.three_le (hX hu)

end Stair
end Wilf
