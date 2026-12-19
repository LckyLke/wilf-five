module

public import Wilf.Five.Profile

@[expose] public section
namespace Wilf.Five
open R29 Finset

def digit (i j : ℕ) := i / 2^j % 2
def bin (i : ℕ) : V4 := fun j => digit i j.val
def pop (i : ℕ) := digit i 0 + digit i 1 + digit i 2 + digit i 3
def submask (i k : ℕ) : Bool :=
  digit i 0 ≤ digit k 0 && digit i 1 ≤ digit k 1 &&
  digit i 2 ≤ digit k 2 && digit i 3 ≤ digit k 3

theorem submask_le {i k : ℕ} (h : submask i k = true) : bin i ≤ bin k := by
  simp only [submask,Bool.and_eq_true, decide_eq_true_eq] at h
  intro j
  fin_cases j <;> first | exact h.1.1.1 | exact h.1.1.2 | exact h.1.2 | exact h.2

def number (v : V4) := v 0 + 2*v 1 + 4*v 2 + 8*v 3

theorem bin_number (u : V4) (h : ∀ i, u i ≤ 1) : bin (number u) = u ∧ number u ≤ 15 := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  constructor
  · funext i
    fin_cases i <;> norm_num [bin,digit,number] <;> omega
  · unfold number; omega

theorem number_bin {i : ℕ} (hi : i ≤ 15) : number (bin i) = i := by
  have e : ∀ i : Fin 16, number (bin i) = i.val := by decide +kernel
  exact e ⟨i,by omega⟩

theorem bin_add {i : ℕ} (hi : i ≤ 15) (j : Dir) (h : bin i j = 0) :
    addLetter (bin i) j = bin (i+2^j.val) ∧ i+2^j.val ≤ 15 := by
  have e : ∀ i : Fin 16, ∀ j : Fin 4, bin i j = 0 →
      (∀ k : Fin 4, addLetter (bin i) j k = bin (i.val+2^j.val) k) ∧ i.val+2^j.val ≤ 15 := by
    decide +kernel
  obtain ⟨hh,h'⟩ := e ⟨i,by omega⟩ j h
  exact ⟨funext hh,h'⟩

theorem pop_len (i : ℕ) : len (bin i) = pop i := by
  simp [len,bin,pop,Fin.sum_univ_succ,add_assoc]

theorem size_bin (i : ℕ) : suppSize (bin i) = pop i := by
  have h : ∀ j ∈ supp (bin i), bin i j = 1 := by
    intro j hj
    have := mem_supp.mp hj
    have h' : bin i j < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [← pop_len,← len_supp,sum_congr rfl h,sum_const,smul_eq_mul,mul_one,size_supp]

theorem bin_zero : bin 0 = 0 := by
  funext j
  simp [bin,digit]
theorem bin_ne {i : ℕ} (hi : i ∈ Icc 1 15) : bin i ≠ 0 := by
  intro h
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  have := number_bin b
  rw [h,show number 0 = 0 by rfl] at this
  omega

def square (u : V4) : V4 := fun j => if 0 < u j then 1 else 0
theorem square_le (u : V4) : square u ≤ u := by
  intro j; change (if 0 < u j then 1 else 0 : ℕ) ≤ u j; split <;> omega
theorem square_small (u : V4) (j : Dir) : square u j ≤ 1 := by
  unfold square; split <;> omega
theorem size_square (u : V4) : suppSize (square u) = suppSize u := by
  rw [← size_supp, ← size_supp u]; congr 1; ext j; simp only [mem_supp,square]; split <;> omega
theorem len_square (u : V4) : len (square u) = suppSize u := by
  simp only [len,square,suppSize,card_filter]

theorem square_eq {u : V4} (h : len u = suppSize u) : square u = u := by
  have hle := square_le u
  by_contra hn
  have e : ∃ j, square u j < u j := by
    by_contra! h'
    exact hn (le_antisymm hle h')
  obtain ⟨j,hj⟩ := e
  have hh : len (square u) < len u := sum_lt_sum (fun k _ => hle k) ⟨j,mem_univ _,hj⟩
  rw [len_square,h] at hh
  exact lt_irrefl _ hh

theorem out_square (A : Stair4) (u : V4) :
    (out A (square u)).card ≤ (out A u).card := by
  apply card_le_card
  intro j hj
  obtain ⟨hn,hj⟩ := mem_out.mp hj
  have he : u j = 0 := by unfold square at hj; split at hj <;> omega
  refine mem_out.mpr ⟨fun h => hn (A.down h ?_),he⟩
  intro k
  by_cases hk : k = j
  · simp [addLetter,hk,he,square]
  · simpa [addLetter,hk] using square_le u k

theorem len_next {u v : V4} (h : u ≤ v) :
    len u + ∑ j, (v j - u j) = len v := by
  unfold len
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => Nat.add_sub_of_le (h j)

theorem ht_distance {A : Stair4} {u v : V4} (hv : v ∈ A.T) (h : u ≤ v) :
    len v + A.ht v ≤ len u + A.ht u := by
  obtain ⟨z,hz,hvz,hmax⟩ := A.exists_ht hv
  have hu := A.le_ht hz (h.trans hvz)
  have := len_next (h.trans hvz)
  have e := len_next hvz
  omega

end Wilf.Five
