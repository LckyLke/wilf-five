module

public import Wilf.Nog3

/-!
# Staircases without a full-support minimal non-member: sums over `T`, maximal elements
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable (S : Stair) {i j k : Fin 3}

/-- Sums over `T` by the pattern of zero coordinates. -/
theorem sum_split (G : V → ℕ) : ∑ u ∈ S.T, G u = G 0 + ∑ j, ∑ u ∈ S.axp j, G u
    + ∑ k, ∑ u ∈ S.pl k, G u + ∑ u ∈ S.inn, G u := by
  classical
  have key : ∀ u : V, G u = (if u = 0 then G u else 0)
      + ∑ j, (if 1 ≤ u j ∧ ∀ l, l ≠ j → u l = 0 then G u else 0)
      + ∑ k, (if u k = 0 ∧ ∀ l, l ≠ k → 1 ≤ u l then G u else 0)
      + (if ∀ l, 1 ≤ u l then G u else 0) := by
    intro u
    have hu0 : u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨a, b, c⟩; funext l; fin_cases l <;> assumption
    have hd : (if u = 0 then G u else 0) = if u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 then G u else 0 :=
      if_congr hu0 rfl rfl
    rw [hd]
    have e : ∀ q : Fin 3 → Prop, (∀ l, q l) ↔ q 0 ∧ q 1 ∧ q 2 := fun q => by
      constructor
      · exact fun h => ⟨h 0, h 1, h 2⟩
      · rintro ⟨a, b, c⟩ l; fin_cases l <;> assumption
    simp only [Fin.sum_univ_three, e]
    rcases Nat.eq_zero_or_pos (u 0) with a | a <;> rcases Nat.eq_zero_or_pos (u 1) with b | b <;>
      rcases Nat.eq_zero_or_pos (u 2) with c | c <;>
      simp [a, b, c, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero.1]
  have h0 : ∑ u ∈ S.T, (if u = (0 : V) then G u else 0) = G 0 := by
    rw [sum_ite_eq' S.T (0 : V) G, ite_eq_left S.zero]
  calc ∑ u ∈ S.T, G u = ∑ u ∈ S.T, ((if u = (0 : V) then G u else 0)
        + ∑ j, (if 1 ≤ u j ∧ ∀ l, l ≠ j → u l = 0 then G u else 0)
        + ∑ k, (if u k = 0 ∧ ∀ l, l ≠ k → 1 ≤ u l then G u else 0)
        + (if ∀ l, 1 ≤ u l then G u else 0)) := sum_congr rfl fun u _ => key u
    _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h0, sum_comm,
          sum_comm (s := S.T) (t := univ)]
        simp only [axp, pl, inn, sum_filter]

theorem sum_pl_split (k : Fin 3) (G : V → ℕ) :
    ∑ u ∈ S.pl k, G u = ∑ u ∈ S.Rp k, G u + ∑ u ∈ S.Np k, G u := by
  unfold Rp Np
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- The multiplicity of a maximal element. -/
def mu (t : V) : ℕ := ∑ l, (t l + 1)

theorem mu_eq (h : D3 i j k) (t : V) : mu t = t i + 1 + (t j + 1) + (t k + 1) :=
  sum3 h fun l => t l + 1

/-- Maximal elements of multiplicity at least `v`. -/
def Kv (v : ℕ) : ℕ := (S.mx.filter fun t => v ≤ mu t).card

/-- The layer cake lower bound. -/
def J : ℕ := ∑ v ∈ Ico 1 7, C2 (S.Kv v)

theorem sum_ge_C2 (X : Finset V) (s : V → ℕ) (hs : Set.InjOn s X) : C2 X.card ≤ ∑ t ∈ X, s t := by
  classical
  rw [← sum_image (f := fun y => y) hs, ← card_image_of_injOn hs]
  generalize X.image s = Y
  induction Y using Finset.induction_on_max with
  | empty => simp [C2]
  | insert a Y ha ih =>
    have hn : a ∉ Y := fun h => lt_irrefl _ (ha a h)
    rw [card_insert_of_notMem hn, sum_insert hn, C2_succ]
    have : Y.card ≤ a := by
      have : Y ⊆ range a := fun x hx => mem_range.2 (ha x hx)
      simpa using card_le_card this
    omega

/-- Distances of the line ends: heights plus the layer cake. -/
theorem dst_ge_J {p : Fin 3 → ℕ} {M : ℕ} (hp : ∀ i, S.T.card + 1 ≤ p i)
    (hM : ∀ u ∈ S.T, wt p u ≤ M)
    (hinj : ∀ u ∈ S.mx, ∀ v ∈ S.mx, wt p u = wt p v → u = v) :
    (S.T.card + 1) * S.Qh + S.J ≤ S.Dst p M := by
  classical
  set s : V → ℕ := fun t => M - wt p t with hs
  have hsi : ∀ u ∈ S.mx, ∀ v ∈ S.mx, s u = s v → u = v := fun u hu v hv he => by
    refine hinj u hu v hv ?_
    have b1 := hM u (S.mem_mx.1 hu).1
    have b2 := hM v (S.mem_mx.1 hv).1
    simp only [hs] at he
    omega
  have hstep : ∀ u ∈ S.T, ∀ i, (S.T.card + 1) * S.ht (S.tv i u)
      + (if S.tv i u ∈ S.mx then s (S.tv i u) else 0) ≤ M - wt p (S.tv i u) := by
    intro u hu i
    by_cases hm : S.tv i u ∈ S.mx
    · rw [ite_eq_left hm, S.ht_eq_zero_of_mx hm]
      simp only [hs]; omega
    · rw [ite_eq_right hm]
      exact wt_ht hp hM (S.tv_mem hu i).1
  have hsum := sum_le_sum fun u hu => sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
    hstep u hu i
  simp only [sum_add_distrib] at hsum
  have e1 : ∑ u ∈ S.T, ∑ i : Fin 3, (S.T.card + 1) * S.ht (S.tv i u) = (S.T.card + 1) * S.Qh := by
    unfold Qh
    rw [mul_sum]
    exact sum_congr rfl fun u _ => (mul_sum _ _ _).symm
  have e2 : ∑ u ∈ S.T, ∑ i : Fin 3, (if S.tv i u ∈ S.mx then s (S.tv i u) else 0)
      = ∑ t ∈ S.mx, mu t * s t := by
    rw [sum_comm]
    have : ∀ i : Fin 3, ∑ u ∈ S.T, (if S.tv i u ∈ S.mx then s (S.tv i u) else 0)
        = ∑ t ∈ S.mx, (t i + 1) * s t := by
      intro i
      rw [← sum_filter]
      have hmaps : ∀ u ∈ S.T.filter fun u => S.tv i u ∈ S.mx, S.tv i u ∈ S.mx :=
        fun u hu => (mem_filter.1 hu).2
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun t ht => ?_
      rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, smul_eq_mul]
      congr 1
      have h := d3c i
      have htT := (S.mem_mx.1 ht).1
      rw [← card_range (t i + 1)]
      refine card_nbij' (fun u => u i) (fun x => pt i (i + 1) x (t (i + 1)) (t (i + 2)))
        ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hu1, hu2⟩ := mem_filter.1 (mem_coe.1 hu)
        obtain ⟨huT, -⟩ := mem_filter.1 hu1
        have hle : u i ≤ S.tv i u i := (S.tv_mem huT i).2 i
        rw [hu2] at hle
        simp only [coe_range, Set.mem_Iio]
        omega
      · intro x hx
        simp only [coe_range, Set.mem_Iio] at hx
        have hmem : pt i (i + 1) x (t (i + 1)) (t (i + 2)) ∈ S.T := by
          have htT' : pt i (i + 1) (t i) (t (i + 1)) (t (i + 2)) ∈ S.T := by
            rw [← eq_pt h t]; exact htT
          exact S.mono h htT' (by omega) le_rfl le_rfl
        have e : S.tv i (pt i (i + 1) x (t (i + 1)) (t (i + 2))) = t := by
          rw [S.tv_pt h]
          have := S.tv_of_mx ht i
          unfold tv at this
          exact this
        refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨hmem, ?_⟩, e⟩)
        rw [e]; exact ht
      · intro u hu
        obtain ⟨-, hu2⟩ := mem_filter.1 (mem_coe.1 hu)
        simp only
        apply ext3 h
        · rw [pt_i h]
        · rw [pt_j h, ← hu2, S.tv_ne h.1.symm]
        · rw [pt_k h, ← hu2, S.tv_ne h.2.1.symm]
      · intro x _
        exact pt_i h _ _ _
    rw [sum_congr rfl fun i _ => this i, sum_comm]
    exact sum_congr rfl fun t _ => by unfold mu; rw [sum_mul]
  rw [e1, e2] at hsum
  have e3 : S.J ≤ ∑ t ∈ S.mx, mu t * s t := by
    unfold J
    have a1 : ∀ v ∈ Ico 1 7, C2 (S.Kv v) ≤ ∑ t ∈ S.mx, if v ≤ mu t then s t else 0 := by
      intro v _
      rw [← sum_filter]
      refine sum_ge_C2 _ _ fun t ht u hu he => ?_
      exact hsi t (mem_filter.1 (mem_coe.1 ht)).1 u (mem_filter.1 (mem_coe.1 hu)).1 he
    refine (sum_le_sum a1).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have : (Ico 1 7).filter (fun v => v ≤ mu t) ⊆ Ico 1 (mu t + 1) := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_Ico.2 ⟨(mem_Ico.1 h1).1, by omega⟩
    have := card_le_card this
    simpa using this
  have e4 : S.Dst p M = ∑ u ∈ S.T, ∑ i, (M - wt p (S.tv i u)) := rfl
  omega

/-- Lower bound for the number of maximal elements of a given multiplicity. -/
theorem Kv_ge (hax : ∀ l, 2 ≤ S.ax l) (v : ℕ) :
    ∑ l, (if v ≤ S.ax l + 2 then S.tau l else 0)
      + ∑ k, ((S.C k).filter fun t => v ≤ mu t).card
      + (S.mi.filter fun t => v ≤ mu t).card ≤ S.Kv v := by
  classical
  have hK : S.Kv v = ∑ u ∈ S.T, if u ∈ S.mx ∧ v ≤ mu u then 1 else 0 := by
    unfold Kv
    rw [← card_filter]
    congr 1
    ext t
    rw [mem_filter, mem_filter]
    exact ⟨fun h => ⟨(S.mem_mx.1 h.1).1, h⟩, fun h => h.2⟩
  rw [hK, S.sum_split]
  have h1 : ∀ l, (if v ≤ S.ax l + 2 then S.tau l else 0)
      ≤ ∑ u ∈ S.axp l, if u ∈ S.mx ∧ v ≤ mu u then 1 else 0 := by
    intro l
    by_cases hv : v ≤ S.ax l + 2
    · rw [ite_eq_left hv]
      unfold tau
      by_cases ht : av l (S.ax l - 1) ∈ S.mx
      · rw [ite_eq_left ht]
        have h := d3c l
        have hl := hax l
        have hmem : av l (S.ax l - 1) ∈ S.axp l := by
          refine mem_filter.2 ⟨av_mem.2 (by omega), ?_, fun q hq => ?_⟩
          · rw [av_eq h, pt_i h]; omega
          · rw [av_eq h]
            rcases h.all q with rfl | rfl | rfl
            · exact absurd rfl hq
            · exact pt_j h _ _ _
            · exact pt_k h _ _ _
        have := single_le_sum (f := fun u => if u ∈ S.mx ∧ v ≤ mu u then 1 else 0)
          (fun _ _ => Nat.zero_le _) hmem
        have hmu : v ≤ mu (av l (S.ax l - 1)) := by
          rw [mu_eq h, av_eq h, pt_i h, pt_j h, pt_k h]; omega
        rw [ite_eq_left ⟨ht, hmu⟩] at this
        exact this
      · rw [ite_eq_right ht]; exact Nat.zero_le _
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  have h2 : ∀ k, ((S.C k).filter fun t => v ≤ mu t).card
      = ∑ u ∈ S.pl k, if u ∈ S.mx ∧ v ≤ mu u then 1 else 0 := by
    intro k
    rw [← card_filter, C, filter_filter]
  have h3 : (S.mi.filter fun t => v ≤ mu t).card
      = ∑ u ∈ S.inn, if u ∈ S.mx ∧ v ≤ mu u then 1 else 0 := by
    rw [← card_filter, mi, filter_filter]
  rw [h3, sum_congr rfl fun k _ => h2 k]
  have := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin 3))) => h1 l
  omega

end Wilf.Stair
