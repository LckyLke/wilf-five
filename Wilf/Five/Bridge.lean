module

public import Mathlib
public import Wilf.Five.Jall
public import Wilf.ThreeE

@[expose] public section

/-!
This file derives the semigroup inequality from a local certificate.
The construction for every relevant staircase is proved in Wilf.Five.Assembly
and applied in Wilf.WilfFiveAll.
-/

open Finset
namespace Wilf.R29
open NumSgp

def levels : Finset ℕ := Ico 1 10

def squares (x : ℕ → ℝ) : ℝ := ∑ j ∈ levels, x j ^ 2

def reward (x : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ levels, if j ≤ b then x j else 0

noncomputable def localValue (x : ℕ → ℝ) (b H : ℕ) : ℝ :=
  (b : ℝ) * (min H 4 : ℕ) + reward x b - (3/2 + squares x / 2 + 1/250)

/-- Rows are measured after division by 2,000,000. Multipliers are absorbed
    in the rows. The last condition controls the total constant term. -/
structure Certificate (A : Stair4) where
  x : ℕ → ℝ
  rows : Finset ℕ
  term : ℕ → V4 → ℝ
  rhs : ℕ → ℝ
  lower : ∀ i ∈ rows, rhs i ≤ ∑ y ∈ A.T.erase 0, term i y
  point : ∀ y ∈ A.T.erase 0, (∑ i ∈ rows, term i y) ≤ localValue x (A.mu y) (A.ht y)
  constant : squares x / 2 + (∑ j ∈ levels, x j) / 2 + 9/128 - 237/250 <
    ∑ i ∈ rows, rhs i

theorem c2 (n : ℕ) : (Stair.C2 n : ℝ) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp [Stair.C2]
  | succ n ih =>
    rw [Stair.C2_succ, Nat.cast_add, ih, Nat.cast_succ]
    ring

theorem one_level {m : ℝ} (hm : 16 ≤ m) (x : ℝ) (l : ℕ) :
    l*x - m*x^2/2 - x/2 - 1/128 ≤ (Stair.C2 l : ℝ)/m := by
  rw [c2]
  apply (le_div_iff₀ (by linarith : 0 < m)).mpr
  linarith only [hm, sq_nonneg (2*(l : ℝ)-2*m*x-1)]

theorem distinct_bound (A : Stair4) (x : ℕ → ℝ) {m : ℝ} (hm : 16 ≤ m) :
    (∑ y ∈ A.T, reward x (A.mu y)) - m*squares x/2 -
      (∑ j ∈ levels, x j)/2 - 9/128 ≤ (A.Ja 10 : ℝ) / m := by
  have hc : levels.card = 9 := by decide
  have ht := sum_le_sum (s := levels) fun j _ => one_level hm (x j) (A.Ka j)
  have he : (∑ y ∈ A.T, reward x (A.mu y)) = ∑ j ∈ levels, (A.Ka j : ℝ)*x j := by
    unfold reward
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp only [sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, hc, nsmul_eq_mul] at ht
  rw [he, StairN.Ja, Nat.cast_sum]
  change _ ≤ (∑ j ∈ levels, (Stair.C2 (A.Ka j) : ℝ)) / m
  unfold squares
  norm_num at ht
  linarith only [ht]

theorem mu_zero (A : Stair4) : A.mu 0 = 0 := by
  have hf : (univ.filter fun i => Function.update (0 : V4) i ((0 : V4) i + 1) ∉ A.T) = ∅ := by
    ext i
    simp [A.unit i]
  unfold StairN.mu
  rw [hf, sum_empty]

theorem price_bound (A : Stair4) (C : Certificate A) :
    (∑ i ∈ C.rows, C.rhs i) ≤ (A.Q : ℝ) + (∑ y ∈ A.T, reward C.x (A.mu y))
      - ((A.T.card : ℝ)-1) * (3/2 + squares C.x/2 + 1/250) := by
  have hp := sum_le_sum C.lower
  rw [sum_comm] at hp
  have ht := le_trans hp (sum_le_sum C.point)
  let f := fun y : V4 => (A.mu y : ℝ) * (A.ht y : ℝ) + reward C.x (A.mu y)
  have he : (∑ y ∈ A.T.erase 0, f y) = (A.Q : ℝ) + ∑ y ∈ A.T, reward C.x (A.mu y) := by
    have hz : f 0 = 0 := by
      simp only [f, mu_zero, Nat.cast_zero, zero_mul, zero_add]
      apply sum_eq_zero
      intro j hj
      have := (mem_Ico.mp hj).1
      simp [show ¬ j ≤ 0 by omega]
    rw [← add_zero (∑ y ∈ A.T.erase 0, f y), ← hz, sum_erase_add _ _ A.zero,
        StairN.Q_eq_sum_mu, Nat.cast_sum]
    simp only [f, sum_add_distrib, Nat.cast_mul]
  have hcard : ((A.T.erase 0).card : ℝ) = (A.T.card : ℝ)-1 := by
    rw [card_erase_of_mem A.zero, Nat.cast_sub (card_pos.mpr ⟨0,A.zero⟩), Nat.cast_one]
  refine ht.trans ?_
  unfold localValue
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← he]
  refine sub_le_sub ?_ le_rfl
  refine sum_le_sum fun y _ => add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)


theorem combined (A : Stair4) (C : Certificate A) (hm : 16 ≤ (A.T.card : ℝ)) :
    ((A.T.card : ℝ)-238)/250 + 3/2*((A.T.card : ℝ)-1) <
      (A.Q : ℝ) + (A.Ja 10 : ℝ) / A.T.card := by
  linarith only [C.constant, price_bound A C, distinct_bound A C.x hm]

theorem exact_dst {S : NumSgp} {σ : Fin 4 ≃ S.Gen} {A : Stair4}
    (hA : ∀ v, v ∈ A.T ↔ S.Can (upN σ v)) :
    (A.Dst (fun i => (σ i).1) (S.cond + S.mult - 1) : ℝ) =
      S.mult * (5 * (S.left.card : ℝ) - S.cond + 3/2*((S.mult : ℝ)-1)) := by
  have hm := S.mult_pos
  have hM : ∀ u ∈ A.T, StairN.wt (fun i => (σ i).1) u ≤ S.cond + S.mult - 1 :=
    fun u hu => stairN_wt_le hA hu
  have hR := A.reflect hM
  rw [stairN_sum_wt hA, stairN_card hA] at hR
  have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) hR
  have hs := congrArg Nat.cast (α := ℕ) (β := ℝ) S.selmer
  push_cast [Nat.cast_sub (show 1 ≤ S.mult by omega),
    Nat.cast_sub (show 1 ≤ S.cond + S.mult by omega)] at hr hs
  linarith only [hr,hs]

/-- Apply the bounds to a canonical Apéry staircase. -/
theorem integer_bound {S : NumSgp} {σ : Fin 4 ≃ S.Gen} {A : Stair4}
    (hA : ∀ v, v ∈ A.T ↔ S.Can (upN σ v)) (hm : 16 ≤ S.mult)
    (C : Certificate A) :
    S.mult + 250*S.cond ≤ 1250*S.left.card + 237 := by
  have hpos : (0 : ℝ) < S.mult := by exact_mod_cast S.mult_pos
  have hm' : (16 : ℝ) ≤ S.mult := by exact_mod_cast hm
  have hcard := stairN_card hA
  have h₁ := combined A C (by rw [hcard]; exact hm')
  rw [hcard] at h₁
  have h₂ := stairN_dst_ge_Ja hA 10
  rw [hcard] at h₂
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₂
  rw [exact_dst hA, Nat.cast_add, Nat.cast_mul] at h₃
  have h₄ : (A.Q : ℝ) + (A.Ja 10 : ℝ) / S.mult ≤
      5 * (S.left.card : ℝ) - S.cond + 3/2*((S.mult : ℝ)-1) := by
    field_simp
    linarith only [h₃]
  have h₅ : (S.mult : ℝ) + 250*S.cond < 1250*S.left.card + 238 := by
    linarith only [h₁,h₄]
  have h₆ : S.mult + 250*S.cond < 1250*S.left.card + 238 := by exact_mod_cast h₅
  omega

/-- This final theorem is conditional on the combinatorial construction. -/
theorem wilf_of_certificate (S : NumSgp) (he : S.embDim = 5)
    (supply : 16 ≤ S.mult → ∀ (σ : Fin 4 ≃ S.Gen) (A : Stair4),
      (∀ v, v ∈ A.T ↔ S.Can (upN σ v)) → Nonempty (Certificate A)) :
    S.WilfIneq ∧ S.mult + 250*S.cond ≤ 1250*S.left.card + 237 := by
  by_cases hm : 16 ≤ S.mult
  · obtain ⟨σ⟩ := exists_equiv (n := 4) he
    obtain ⟨A, hA, _⟩ := exists_stairN σ
    obtain ⟨C⟩ := supply hm σ A hA
    have h := integer_bound hA hm C
    refine ⟨?_, h⟩
    rw [WilfIneq, he]
    omega
  · have h := S.wilf_of_mult_le_three_mul (by omega)
    refine ⟨h, ?_⟩
    rw [WilfIneq, he] at h
    omega

end Wilf.R29
