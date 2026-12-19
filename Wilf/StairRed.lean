module

public import Wilf.StairBalance
public import Wilf.Pieces

/-!
# The reduction: from `H ≥ E - 2` to a bound for the distances of the line ends
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable (S : Stair)

/-- The weight of a vector. -/
def wt (p : Fin 3 → ℕ) (u : V) : ℕ := ∑ i, u i * p i

theorem tv_mem {u : V} (hu : u ∈ S.T) (i : Fin 3) : S.tv i u ∈ S.T ∧ u ≤ S.tv i u := by
  have h := d3c i
  rw [eq_pt h u] at hu ⊢
  have h1 := (S.lt_ln h).2 hu
  rw [S.tv_pt h]
  exact ⟨(S.lt_ln h).1 (by omega), pt_le h _ _ _ (by omega) le_rfl le_rfl⟩

theorem tv_of_mx {t : V} (ht : t ∈ S.mx) (i : Fin 3) : S.tv i t = t := by
  obtain ⟨h1, h2⟩ := S.mem_mx.1 ht
  obtain ⟨h3, h4⟩ := S.tv_mem h1 i
  exact h2 _ h3 h4

theorem tv_i (i : Fin 3) (u : V) : S.tv i u i = S.ln i (i + 1) (u (i + 1)) (u (i + 2)) - 1 :=
  pt_i (d3c i) _ _ _

theorem tv_ne {i l : Fin 3} (hl : l ≠ i) (u : V) : S.tv i u l = u l := by
  have h := d3c i
  rcases h.all l with rfl | rfl | rfl
  · exact absurd rfl hl
  · exact pt_j h _ _ _
  · exact pt_k h _ _ _

/-- Counting the pairs `(u, i)` whose line ends in a maximal element. -/
theorem count_mx (i : Fin 3) :
    (S.T.filter fun u => S.tv i u ∈ S.mx).card = ∑ t ∈ S.mx, (t i + 1) := by
  classical
  have h := d3c i
  have hmaps : ∀ u ∈ S.T.filter fun u => S.tv i u ∈ S.mx, S.tv i u ∈ S.mx :=
    fun u hu => (mem_filter.1 hu).2
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun t ht => ?_
  have htT := (S.mem_mx.1 ht).1
  rw [← card_range (t i + 1)]
  refine card_nbij' (fun u => u i) (fun x => pt i (i + 1) x (t (i + 1)) (t (i + 2))) ?_ ?_ ?_ ?_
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

/-- The total height of the line ends. -/
def Qh : ℕ := ∑ u ∈ S.T, ∑ i, S.ht (S.tv i u)

/-- `Q + E' = H + 3m`, where `E'` is the sum over the maximal elements. -/
theorem Qh_eq : S.Qh + S.EM = S.H + 3 * S.T.card := by
  classical
  have h1 : ∀ u ∈ S.T, ∀ i : Fin 3, S.ht (S.tv i u) + (if S.tv i u ∈ S.mx then 1 else 0)
      = S.h1 (S.tv i u) + 1 := by
    intro u hu i
    unfold Stair.h1
    by_cases hm : S.tv i u ∈ S.mx
    · rw [ite_eq_left hm, S.ht_eq_zero_of_mx hm]
    · rw [ite_eq_right hm]
      have := S.ht_pos_of_not_mx (S.tv_mem hu i).1 hm
      omega
  have h2 : ∑ u ∈ S.T, ∑ i : Fin 3, (if S.tv i u ∈ S.mx then 1 else 0) = S.EM := by
    rw [sum_comm]
    unfold EM
    rw [sum_comm (s := S.mx)]
    exact sum_congr rfl fun i _ => by rw [← S.count_mx i, card_filter]
  have h3 := sum_congr (s₁ := S.T) rfl fun u hu => sum_congr (s₁ := (univ : Finset (Fin 3))) rfl
    fun i _ => h1 u hu i
  simp only [sum_add_distrib] at h3
  rw [h2] at h3
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
  unfold Qh H
  omega

/-- The distances of the line ends from `M`. -/
def Dst (p : Fin 3 → ℕ) (M : ℕ) : ℕ := ∑ u ∈ S.T, ∑ i, (M - wt p (S.tv i u))

variable {S}

theorem wt_ht {p : Fin 3 → ℕ} {M m : ℕ} (hp : ∀ i, m + 1 ≤ p i) (hM : ∀ u ∈ S.T, wt p u ≤ M)
    {u : V} (hu : u ∈ S.T) : (m + 1) * S.ht u ≤ M - wt p u := by
  obtain ⟨v, hv, huv, hvs⟩ := S.exists_ht hu
  have h1 := hM v hv
  have h2 : wt p u + (m + 1) * S.ht u ≤ wt p v := by
    unfold wt
    rw [← hvs, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h3 : u i ≤ v i := huv i
    have h4 : (m + 1) * (v i - u i) ≤ (v i - u i) * p i := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (hp i)
    have h5 : u i * p i + (v i - u i) * p i = v i * p i := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  omega

/-- **Reflection**: `4 ∑ w + ∑ (M - w(top)) = 3 m M`. -/
theorem reflect {p : Fin 3 → ℕ} {M : ℕ} (hM : ∀ u ∈ S.T, wt p u ≤ M) :
    4 * ∑ u ∈ S.T, wt p u + S.Dst p M = 3 * (S.T.card * M) := by
  classical
  have hr : ∀ i : Fin 3, ∑ u ∈ S.T, u i = ∑ u ∈ S.T, (S.tv i u i - u i) := by
    intro i
    have h := d3c i
    have hinv : ∀ (u : V) (a : ℕ), S.tv i (Function.update u i a) i = S.tv i u i := fun u a => by
      rw [S.tv_i, S.tv_i, Function.update_of_ne h.1.symm, Function.update_of_ne h.2.1.symm]
    have := sum_reflect_eq S.T i (fun _ => 0) (fun u => S.tv i u i) (fun _ _ => rfl) hinv
      (fun _ _ => Nat.zero_le _) (fun u hu => (S.tv_mem hu i).2 i) (fun u hu a _ ha => by
        have htv := (S.tv_mem hu i).1
        refine S.down htv fun l => ?_
        by_cases hl : l = i
        · subst hl; rw [Function.update_self]; exact ha
        · rw [Function.update_of_ne hl, S.tv_ne hl])
    simpa using this
  have hw : ∀ u ∈ S.T, ∀ i, wt p (S.tv i u) = wt p u + (S.tv i u i - u i) * p i := by
    intro u hu i
    have h := d3c i
    have hle : u i ≤ S.tv i u i := (S.tv_mem hu i).2 i
    unfold wt
    rw [sum3 h, sum3 h, S.tv_ne h.1.symm, S.tv_ne h.2.1.symm]
    have : u i * p i + (S.tv i u i - u i) * p i = S.tv i u i * p i := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hD : S.Dst p M + ∑ u ∈ S.T, ∑ i, wt p (S.tv i u) = 3 * (S.T.card * M) := by
    unfold Dst
    rw [← sum_add_distrib]
    have e3 : ∀ u ∈ S.T, ∑ i, (M - wt p (S.tv i u)) + ∑ i, wt p (S.tv i u) = 3 * M :=
      fun u hu => by
        rw [← sum_add_distrib, sum_congr rfl fun i _ =>
          Nat.sub_add_cancel (hM _ (S.tv_mem hu i).1), sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    rw [sum_congr rfl e3, sum_const, smul_eq_mul]
    ring
  have hW : ∑ u ∈ S.T, ∑ i, wt p (S.tv i u) = 4 * ∑ u ∈ S.T, wt p u := by
    rw [sum_congr rfl fun u hu => sum_congr rfl fun i _ => hw u hu i]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_sum, sum_comm (s := S.T)]
    have : ∑ i : Fin 3, ∑ u ∈ S.T, (S.tv i u i - u i) * p i = ∑ u ∈ S.T, wt p u := by
      unfold wt
      rw [sum_comm (s := S.T)]
      exact sum_congr rfl fun i _ => by rw [← sum_mul, ← hr i, sum_mul]
    rw [this]
    omega
  omega

end Wilf.Stair
