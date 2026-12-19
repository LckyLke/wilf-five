module

public import Wilf.Tile
public import Wilf.StairLabel

/-!
# Theorem G: the master inequality
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable (S : Stair) {i j k : Fin 3}

open Classical in
/-- Sum over the maximal elements on an axis. -/
theorem sum_tip_le' (i : Fin 3) :
    ∑ t ∈ S.mx.filter (fun t => t (i + 1) = 0 ∧ t (i + 2) = 0), (t i + 1) ≤ S.ax i * S.tau i := by
  have h := d3c i
  rcases (S.mx.filter (fun t => t (i + 1) = 0 ∧ t (i + 2) = 0)).eq_empty_or_nonempty with he | ⟨t, ht⟩
  · rw [he, sum_empty]; exact Nat.zero_le _
  · have htau : S.tau i = 1 := by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
      have e : t = pt (i + 1) i 0 (t i) 0 := by
        apply ext3 h.ij
        · rw [pt_i h.ij, h2]
        · rw [pt_j h.ij]
        · rw [pt_k h.ij, h3]
      have hl := S.last_of_mx h.ij (c := t i) (by rw [← e]; exact h1)
      have e2 : av i (S.ax i - 1) = t := by
        rw [av_eq h]
        apply ext3 h
        · rw [pt_i h]; omega
        · rw [pt_j h, h2]
        · rw [pt_k h, h3]
      unfold tau
      rw [e2, ite_eq_left h1]
    rw [htau, Nat.mul_one]
    exact S.sum_tip_le i

open Classical in
theorem sum_dir_le' (i : Fin 3) : ∑ t ∈ S.mx, (t i + 1)
    ≤ ∑ c ∈ Ico 1 (S.ax (i + 1)), (if S.Real i (i + 1) c then S.n i (i + 1) c else 0)
      + ∑ c ∈ Ico 1 (S.ax (i + 2)), (if S.Real i (i + 2) c then S.n i (i + 2) c else 0)
      + S.ax i * S.tau i + S.gam i * S.g i := by
  have h1 := S.sum_own_le (d3c i)
  have h2 := S.sum_own_le (d3d i)
  have h3 := S.sum_tip_le' i
  have h4 := S.sum_lg i
  have key : ∑ t ∈ S.mx, (t i + 1) ≤ ∑ t ∈ S.mx, ((if S.Own t i (i + 1) then t i + 1 else 0)
      + (if S.Own t i (i + 2) then t i + 1 else 0)
      + (if t (i + 1) = 0 ∧ t (i + 2) = 0 then t i + 1 else 0)
      + (if S.Lg t i then t i + 1 else 0)) := by
    refine sum_le_sum fun t _ => ?_
    by_cases ha : S.La t i
    · rw [ite_eq_left (own_a ha)]; omega
    · by_cases hb : S.Lb t i
      · rw [ite_eq_left (own_b hb)]; omega
      · by_cases h0 : t (i + 1) = 0 ∧ t (i + 2) = 0
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_left (show S.Lg t i from ⟨ha, hb, h0⟩)]; omega
  have e : ∑ t ∈ S.mx, ((if S.Own t i (i + 1) then t i + 1 else 0)
      + (if S.Own t i (i + 2) then t i + 1 else 0)
      + (if t (i + 1) = 0 ∧ t (i + 2) = 0 then t i + 1 else 0)
      + (if S.Lg t i then t i + 1 else 0))
      = ∑ t ∈ S.mx.filter (fun t => S.Own t i (i + 1)), (t i + 1)
        + ∑ t ∈ S.mx.filter (fun t => S.Own t i (i + 2)), (t i + 1)
        + ∑ t ∈ S.mx.filter (fun t => t (i + 1) = 0 ∧ t (i + 2) = 0), (t i + 1)
        + ∑ t ∈ S.mx.filter (S.Lg · i), (t i + 1) := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_filter, sum_filter, sum_filter,
      sum_filter]
  rw [e] at key
  generalize S.ax i * S.tau i = z at *
  generalize S.gam i * S.g i = z' at *
  omega

open Classical in
/-- **Lemma 2**, with the axes whose last point is not maximal. -/
theorem lemma2' : ∑ t ∈ S.mx, ∑ i, (t i + 1) + 2 * S.inn.card + 2
    + (∑ j, ∑ c ∈ Ico 1 (S.ax j), ((if S.Real (j + 1) j c then 0 else S.n (j + 1) j c)
      + (if S.Real (j + 2) j c then 0 else S.n (j + 2) j c)))
    ≤ 2 * S.T.card + ∑ j, S.ax j * S.tau j + ∑ k, S.gam k * S.g k := by
  have hlen := S.sum_len
  have hsplit : ∑ j, ∑ c ∈ Ico 1 (S.ax j), (S.n (j + 1) j c + S.n (j + 2) j c)
      = (∑ j, ∑ c ∈ Ico 1 (S.ax j), ((if S.Real (j + 1) j c then 0 else S.n (j + 1) j c)
          + (if S.Real (j + 2) j c then 0 else S.n (j + 2) j c)))
        + (∑ j, ∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 1) j c then S.n (j + 1) j c else 0)
          + ∑ j, ∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 2) j c then S.n (j + 2) j c else 0)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> omega
  have hmain : ∑ t ∈ S.mx, ∑ i, (t i + 1)
      ≤ ∑ j, ∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 1) j c then S.n (j + 1) j c else 0)
        + ∑ j, ∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 2) j c then S.n (j + 2) j c else 0)
        + ∑ j, S.ax j * S.tau j + ∑ k, S.gam k * S.g k := by
    rw [sum_comm]
    have h1 := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => S.sum_dir_le' i
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1
    have a : ∑ i, ∑ c ∈ Ico 1 (S.ax (i + 1)), (if S.Real i (i + 1) c then S.n i (i + 1) c else 0)
        = ∑ j, ∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 2) j c then S.n (j + 2) j c else 0) := by
      rw [← fin3_shift (fun j => ∑ c ∈ Ico 1 (S.ax j),
        (if S.Real (j + 2) j c then S.n (j + 2) j c else 0))]
      refine sum_congr rfl fun i _ => ?_
      simp only [f12]
    have b : ∑ i, ∑ c ∈ Ico 1 (S.ax (i + 2)), (if S.Real i (i + 2) c then S.n i (i + 2) c else 0)
        = ∑ j, ∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 1) j c then S.n (j + 1) j c else 0) := by
      rw [← fin3_shift2 (fun j => ∑ c ∈ Ico 1 (S.ax j),
        (if S.Real (j + 1) j c then S.n (j + 1) j c else 0))]
      refine sum_congr rfl fun i _ => ?_
      simp only [f21]
    rw [a, b] at h1
    omega
  omega

open Classical in
/-- Realized lines of one family have different owners. -/
theorem real_count (_h : D3 i j k) : ∑ c ∈ Ico 1 (S.ax j), (if S.Real i j c then 1 else 0)
    ≤ (S.mx.filter fun t => S.Own t i j).card := by
  rw [← card_filter]
  refine le_trans (card_le_card ?_) (card_image_le (f := fun t : V => t j))
  intro c hc
  obtain ⟨-, t, ht, htj, ho⟩ := mem_filter.1 hc
  exact mem_image.2 ⟨t, mem_filter.2 ⟨ht, ho⟩, htj⟩

theorem tau_count (_hax : ∀ l, 2 ≤ S.ax l) (i : Fin 3) : S.tau i
    ≤ (S.mx.filter fun t => t (i + 1) = 0 ∧ t (i + 2) = 0).card := by
  classical
  unfold tau
  split
  · rename_i ht
    have h := d3c i
    refine card_pos.2 ⟨_, mem_filter.2 ⟨ht, ?_, ?_⟩⟩
    · rw [av_eq h, pt_j h]
    · rw [av_eq h, pt_k h]
  · exact Nat.zero_le _

open Classical in
/-- One direction: every maximal element has one label. -/
theorem label_count (hax : ∀ l, 2 ≤ S.ax l) (i : Fin 3) :
    (S.mx.filter fun t => S.Own t i (i + 1)).card + (S.mx.filter fun t => S.Own t i (i + 2)).card
      + S.tau i + S.gam i ≤ S.mx.card := by
  have hne : i + 1 ≠ i + 2 := (d3c i).2.2
  have ht := S.tau_count hax i
  have hg : S.gam i = (S.mx.filter (S.Lg · i)).card := rfl
  have key : (S.mx.filter fun t => S.Own t i (i + 1)).card
      + (S.mx.filter fun t => S.Own t i (i + 2)).card
      + (S.mx.filter fun t => t (i + 1) = 0 ∧ t (i + 2) = 0).card
      + (S.mx.filter (S.Lg · i)).card ≤ S.mx.card := by
    rw [card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, card_eq_sum_ones]
    refine sum_le_sum fun t _ => ?_
    by_cases ha : S.La t i
    · have h1 : ¬ S.Own t i (i + 2) := by
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact hne h.symm
        · exact h.1 ha
      have h2 : ¬ S.Lg t i := fun h => h.1 ha
      have h3 : ¬ (t (i + 1) = 0 ∧ t (i + 2) = 0) := fun h => by have := ha.1; omega
      rw [ite_eq_left (own_a ha), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    · have h1 : ¬ S.Own t i (i + 1) := by
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact ha h
        · exact hne h
      rw [ite_eq_right h1]
      by_cases hb : S.Lb t i
      · have h2 : ¬ S.Lg t i := fun h => h.2.1 hb
        have h3 : ¬ (t (i + 1) = 0 ∧ t (i + 2) = 0) := fun h => by have := hb.2.1; omega
        rw [ite_eq_right h2, ite_eq_right h3, ite_eq_left (own_b hb)]
      · have h2 : ¬ S.Own t i (i + 2) := by
          rintro (⟨-, h⟩ | ⟨-, h⟩)
          · exact ha h
          · exact hb h
        rw [ite_eq_right h2]
        by_cases h3 : t (i + 1) = 0 ∧ t (i + 2) = 0
        · have h4 : ¬ S.Lg t i := fun h => h.2.2 h3
          rw [ite_eq_right h4, ite_eq_left h3]
        · rw [ite_eq_right h3]
          split_ifs <;> omega
  omega

open Classical in
/-- The number of realized lines. -/
noncomputable def nreal : ℕ := ∑ j, (∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 1) j c then 1 else 0)
  + ∑ c ∈ Ico 1 (S.ax j), (if S.Real (j + 2) j c then 1 else 0))

/-- **Lemma 5**: `#real + ∑ tau + ∑ gamma ≤ 3 K`. -/
theorem lemma5 (hax : ∀ l, 2 ≤ S.ax l) :
    S.nreal + ∑ i, S.tau i + ∑ i, S.gam i ≤ 3 * S.mx.card := by
  classical
  have h1 := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => S.label_count hax i
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  have h2 : S.nreal ≤ ∑ j, ((S.mx.filter fun t => S.Own t (j + 1) j).card
      + (S.mx.filter fun t => S.Own t (j + 2) j).card) := by
    unfold nreal
    refine sum_le_sum fun j _ => ?_
    exact Nat.add_le_add (S.real_count (d3a j)) (S.real_count (d3b j))
  rw [sum_add_distrib] at h2
  have a : ∑ i, (S.mx.filter fun t => S.Own t i (i + 1)).card
      = ∑ j, (S.mx.filter fun t => S.Own t (j + 2) j).card := by
    rw [← fin3_shift (fun j => (S.mx.filter fun t => S.Own t (j + 2) j).card)]
    refine sum_congr rfl fun i _ => ?_
    simp only [f12]
  have b : ∑ i, (S.mx.filter fun t => S.Own t i (i + 2)).card
      = ∑ j, (S.mx.filter fun t => S.Own t (j + 1) j).card := by
    rw [← fin3_shift2 (fun j => (S.mx.filter fun t => S.Own t (j + 1) j).card)]
    refine sum_congr rfl fun i _ => ?_
    simp only [f21]
  rw [a, b] at h1
  omega

open Classical in
/-- The weight of a line. -/
noncomputable def wl (i j k : Fin 3) (c : ℕ) : ℤ :=
  3 * (S.pay S.Real i j k c : ℤ) - 4 + (if S.Real i j c then 4 else 0) - (S.fr i j c : ℤ)

/-- The quantity `y = 3 (H - E + 2) + 6 K - 5 - m`, `E = E' - 2 m`. -/
def yy : ℤ := 3 * ((S.H : ℤ) - S.EM + 2 * S.T.card + 2) + 6 * S.mx.card - 5 - S.T.card

/-- **The master inequality.** -/
theorem master (hax : ∀ l, 2 ≤ S.ax l) :
    -6 + ∑ i, (4 * (S.tau i : ℤ) + 6 * ((S.ax i : ℤ) - S.ax i * S.tau i))
      + (10 * (S.inn.card : ℤ) - 2 * ∑ k, ((S.in1 k).card : ℤ))
      - ∑ k, (S.gam k : ℤ) * (6 * S.g k - 4)
      + ∑ j, (∑ c ∈ Ico 1 (S.ax j), S.wl (j + 1) j (j + 2) c
        + ∑ c ∈ Ico 1 (S.ax j), S.wl (j + 2) j (j + 1) c) ≤ 2 * S.yy := by
  classical
  have h2 := S.lemma2'
  have h3 := S.lemma3 S.Real
  have h4 := S.lemma4
  have h5 := S.lemma5 hax
  set Λ := ∑ j, ∑ c ∈ Ico 1 (S.ax j), ((if S.Real (j + 1) j c then 0 else S.n (j + 1) j c)
      + (if S.Real (j + 2) j c then 0 else S.n (j + 2) j c)) with hΛ
  have e1 : ∑ j, (∑ c ∈ Ico 1 (S.ax j), S.wl (j + 1) j (j + 2) c
        + ∑ c ∈ Ico 1 (S.ax j), S.wl (j + 2) j (j + 1) c)
      = 3 * ((∑ j, ∑ c ∈ Ico 1 (S.ax j), (S.pay S.Real (j + 1) j (j + 2) c
            + S.pay S.Real (j + 2) j (j + 1) c) : ℕ) : ℤ)
        + 4 * (S.nreal : ℤ)
        - ((∑ j, (∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 1) j c)
            + ∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 2) j c)) : ℕ) : ℤ)
        - 6 * ∑ j, ((S.ax j : ℤ) - 1) := by
    unfold nreal
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hj : ((S.ax j : ℤ) - 1) = ∑ c ∈ Ico 1 (S.ax j), (1 : ℤ) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have := hax j
      omega
    rw [hj, mul_sum, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold wl
    split_ifs <;> ring
  rw [e1]
  have hg : ∑ k, (S.gam k : ℤ) * (6 * S.g k - 4)
      = 6 * ((∑ k, S.gam k * S.g k : ℕ) : ℤ) - 4 * ((∑ k, S.gam k : ℕ) : ℤ) := by
    push_cast
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have ht : ∑ i, (4 * (S.tau i : ℤ) + 6 * ((S.ax i : ℤ) - S.ax i * S.tau i))
      = 4 * ((∑ i, S.tau i : ℕ) : ℤ) + 6 * ((∑ i, S.ax i : ℕ) : ℤ)
        - 6 * ((∑ i, S.ax i * S.tau i : ℕ) : ℤ) := by
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hi : ∑ k, ((S.in1 k).card : ℤ) = ((∑ k, (S.in1 k).card : ℕ) : ℤ) := by push_cast; rfl
  have hx : ∑ j, ((S.ax j : ℤ) - 1) = ((∑ j, S.ax j : ℕ) : ℤ) - 3 := by
    push_cast
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hg, ht, hi, hx]
  unfold yy EM
  generalize (∑ j, ∑ c ∈ Ico 1 (S.ax j), (S.pay S.Real (j + 1) j (j + 2) c
            + S.pay S.Real (j + 2) j (j + 1) c)) = P at *
  generalize (∑ j, (∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 1) j c)
            + ∑ c ∈ Ico 1 (S.ax j), (1 + S.fr (j + 2) j c))) = Fr at *
  generalize (∑ t ∈ S.mx, ∑ i, (t i + 1)) = EE at *
  generalize (∑ k, S.gam k * S.g k) = Ga at *
  generalize (∑ k, S.gam k) = ga at *
  generalize (∑ i, S.tau i) = ta at *
  generalize (∑ i, S.ax i * S.tau i) = axt at *
  generalize (∑ i, S.ax i) = axs at *
  generalize (∑ k, (S.in1 k).card) = i1 at *
  clear_value Λ
  omega

end Wilf.Stair
