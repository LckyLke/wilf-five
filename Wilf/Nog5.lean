module

public import Wilf.Nog4

/-!
# Staircases without a full-support minimal non-member: the integer inequalities
-/

@[expose] public section

namespace Wilf.Nog

open Wilf.Stair (C2 C2_succ)

/-- One plane: adjacent pairs. -/
theorem plane_adj {c p q x y adj : ℕ} (hx : x + p = c) (hy : y + q = c) (hpq : p + q ≤ c)
    (h1 : adj ≤ c - 1) (h2 : adj ≤ (x - 1) + (y - 1)) :
    adj + (if 1 ≤ x then 1 else 0) + (if 1 ≤ y then 1 else 0)
      ≤ c + (if p + q < c then 1 else 0) := by
  split <;> split <;> split <;> omega

theorem sq_ge (p : ℕ) : 4 * p ≤ p * p + p + 2 * (if 1 ≤ p then 1 else 0) := by
  rcases p with _ | p
  · simp
  · rw [ite_eq_left (by omega)]
    have : p ≤ p * p := Nat.le_mul_self p
    nlinarith

/-- One plane: the number of free points. -/
theorem plane_free {c p q x y R : ℕ} (hx : x + p = c) (hy : y + q = c) (hpq : p + q ≤ c)
    (hR : c * c + c ≤ 2 * R + 2 * (p * q)) :
    3 * c + 2 * (if p + q < c then 1 else 0)
      ≤ R + x + y + (if 1 ≤ x then 1 else 0) + (if 1 ≤ y then 1 else 0) := by
  obtain ⟨r, rfl⟩ : ∃ r, c = p + q + r := ⟨c - (p + q), by omega⟩
  have hx' : x = q + r := by omega
  have hy' : y = p + r := by omega
  subst hx' hy'
  rcases r with _ | r
  · simp only [Nat.add_zero, lt_irrefl, ite_false]
    have h1 := sq_ge p
    have h2 := sq_ge q
    have e : (p + q) * (p + q) = p * p + q * q + 2 * (p * q) := by ring
    simp only [Nat.add_zero] at hR
    rw [e] at hR
    omega
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have h1 : p ≤ p * p := Nat.le_mul_self p
    have h2 : q ≤ q * q := Nat.le_mul_self q
    have h3 : r ≤ r * r := Nat.le_mul_self r
    have h4 : 0 ≤ p * r := Nat.zero_le _
    have h5 : 0 ≤ q * r := Nat.zero_le _
    nlinarith

theorem two_C2 (n : ℕ) : 2 * C2 n + n = n * n := by
  induction n with
  | zero => simp [C2]
  | succ n ih => rw [C2_succ]; nlinarith

theorem C2_mono {a b : ℕ} (h : a ≤ b) : C2 a ≤ C2 b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- From the deficit to the conclusion. -/
theorem finish {m Q J Y : ℕ} (hm : m = Q + 2 + Y) (h : (m + 1) * Y + 2 ≤ J) :
    m * (m - 1) ≤ (m + 1) * Q + J := by
  subst hm
  have : Q + 2 + Y - 1 = Q + 1 + Y := by omega
  rw [this]
  nlinarith

theorem finish0 {m Q J : ℕ} (hm : m ≤ Q + 2) (h : 2 ≤ J ∨ m ≤ Q + 1) :
    m * (m - 1) ≤ (m + 1) * Q + J := by
  rcases m with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    rcases h with h | h
    · have : n ≤ Q + 1 := by omega
      have : (n + 2) * n ≤ (n + 2) * (Q + 1) := Nat.mul_le_mul_left _ this
      nlinarith
    · have : n ≤ Q := by omega
      have : (n + 1 + 1) * n ≤ (n + 1 + 1) * Q := Nat.mul_le_mul_left _ this
      nlinarith

theorem shift {m mm v Y Z : ℕ} (hm : m = mm + v) (hY : Y + v ≤ Z) (hZ : Z ≤ mm + 1) :
    (m + 1) * Y ≤ (mm + 1) * Z := by
  subst hm
  have h1 : v * Y ≤ v * (mm + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (mm + 1) * (Y + v) ≤ (mm + 1) * Z := Nat.mul_le_mul_left _ hY
  nlinarith

/-- Bounded quantifier, easy for the kernel. -/
def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k r => f k && r) n

theorem allN_spec {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) : ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (f n && allN n f) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih h'.2 k hk
    · exact h'.1

/-- One row of the finite check of case (ii). -/
def row2 (I A M kp t s b z k : ℕ) : Bool :=
  !(Nat.ble (kp + z) k && Nat.ble s (k + z)) ||
    Nat.ble (2 * ((3 + A + 3 * I + t + 3 * k + 2 * z - s)
      * (t + b + 2 * kp + 6 * M - (1 + z + 2 * I + 3 * A)) + 2))
      (cond (Nat.beq s 3) 6 5 * ((t + k + M) * (t + k + M - 1)))

def mid2 (I A M kp : ℕ) : Bool :=
  allN 4 fun t => allN 4 fun s => allN 4 fun b => allN 2 fun z =>
    !(Nat.ble (2 * z) s && Nat.ble b s && Nat.ble b t
      && Nat.ble (2 + z + 2 * I + 3 * A) (t + b + 2 * kp + 6 * M)) ||
    allN 16 fun k => row2 I A M kp t s b z k

/-- The finite check of case (ii), for one `I`. -/
def chk2 (I : ℕ) : Bool :=
  allN 9 fun A => !(Nat.ble 3 A && Nat.ble A (I + 2)) || allN 6 fun M => allN 14 fun kp =>
    !(Nat.ble 1 M && Nat.ble (3 * M + kp) (2 * A)
      && Nat.ble (2 * I + 3 * A) (2 * kp + 6 * M + 4)) || mid2 I A M kp

theorem chk2_1 : chk2 1 = true := by decide +kernel
theorem chk2_2 : chk2 2 = true := by decide +kernel
theorem chk2_3 : chk2 3 = true := by decide +kernel
theorem chk2_4 : chk2 4 = true := by decide +kernel
theorem chk2_5 : chk2 5 = true := by decide +kernel
theorem chk2_6 : chk2 6 = true := by decide +kernel

theorem or_spec {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  subst ha; simpa using h

theorem chk2_spec {I A M kp t s b z k : ℕ} (hI : 1 ≤ I) (hI6 : I ≤ 6) (hA : 3 ≤ A)
    (hA' : A ≤ I + 2) (hM : 1 ≤ M) (hkp : 3 * M + kp ≤ 2 * A) (hz : 2 * z ≤ s) (hb : b ≤ s)
    (hbt : b ≤ t) (hY : 2 + z + 2 * I + 3 * A ≤ t + b + 2 * kp + 6 * M) (hk : kp + z ≤ k)
    (hs : s ≤ k + z) (ht3 : t ≤ 3) (hs3 : s ≤ 3) (hk16 : k < 16) :
    2 * ((3 + A + 3 * I + t + 3 * k + 2 * z - s)
      * (t + b + 2 * kp + 6 * M - (1 + z + 2 * I + 3 * A)) + 2)
      ≤ (if s = 3 then 6 else 5) * ((t + k + M) * (t + k + M - 1)) := by
  have hc : chk2 I = true := by
    have : I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 ∨ I = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact chk2_1
    · exact chk2_2
    · exact chk2_3
    · exact chk2_4
    · exact chk2_5
    · exact chk2_6
  have h1 := or_spec (allN_spec hc A (by omega)) (by
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  have h2 := or_spec (allN_spec (allN_spec h1 M (by omega)) kp (by omega)) (by
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  have h3 := or_spec (allN_spec (allN_spec (allN_spec (allN_spec h2 t (by omega)) s (by omega)) b
    (by omega)) z (by omega)) (by
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  have h4 := or_spec (allN_spec h3 k hk16) (by
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega)
  have h5 := Nat.le_of_ble_eq_true h4
  by_cases h3 : s = 3
  · subst h3; simpa using h5
  · rw [ite_eq_right h3]
    have : Nat.beq s 3 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; exact h3
    rw [this] at h5
    exact h5

theorem mul_pred (n : ℕ) : n * (n - 1) = 2 * C2 n := by
  have h := two_C2 n
  rcases n with _ | n
  · simp [C2]
  · simp only [Nat.add_sub_cancel]; nlinarith

theorem big2 {X Y k n c : ℕ} (hk : 16 ≤ k) (hX : X ≤ 34 + 3 * k) (hY : Y ≤ 6) (hn : k ≤ n)
    (hc : 5 ≤ c) : 2 * (X * Y + 2) ≤ c * (n * (n - 1)) := by
  have h1 : X * Y ≤ (34 + 3 * k) * 6 := Nat.mul_le_mul hX hY
  have h2 : k * (k - 1) ≤ n * (n - 1) := Nat.mul_le_mul hn (Nat.sub_le_sub_right hn 1)
  have h3 : 5 * (k * (k - 1)) ≤ c * (n * (n - 1)) := Nat.mul_le_mul hc h2
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : 16 + r - 1 = r + 15 := by omega
  rw [e] at h3
  have h4 : 2 * ((34 + 3 * (16 + r)) * 6 + 2) ≤ 5 * ((16 + r) * (r + 15)) := by nlinarith
  omega

theorem key2 {I A M kp t s b z k X Y : ℕ} (hI : 1 ≤ I) (hA : 3 ≤ A)
    (hA' : A ≤ I + 2) (hM : 1 ≤ M) (hkp : 3 * M + kp ≤ 2 * A) (hz : 2 * z ≤ s) (hb : b ≤ s)
    (hbt : b ≤ t) (hk : kp + z ≤ k) (hs : s ≤ k + z) (ht3 : t ≤ 3) (hs3 : s ≤ 3)
    (hX : X + s = 3 + A + 3 * I + t + 3 * k + 2 * z)
    (hY : 1 + z + 2 * I + 3 * A + Y = t + b + 2 * kp + 6 * M) (hY1 : 1 ≤ Y) :
    2 * (X * Y + 2) ≤ (if s = 3 then 6 else 5) * ((t + k + M) * (t + k + M - 1)) := by
  have hI6 : I ≤ 6 := by omega
  have hY6 : Y ≤ 6 := by omega
  by_cases h16 : k < 16
  · have := chk2_spec hI hI6 hA hA' hM hkp hz hb hbt (by omega) hk hs ht3 hs3 h16
    have e1 : 3 + A + 3 * I + t + 3 * k + 2 * z - s = X := by omega
    have e2 : t + b + 2 * kp + 6 * M - (1 + z + 2 * I + 3 * A) = Y := by omega
    rwa [e1, e2] at this
  · refine big2 (k := k) (by omega) (by omega) hY6 (by omega) ?_
    split <;> omega

theorem mono2 {m n X v Y Y0 : ℕ} (h1 : m + 1 + n = X + v) (h2 : Y + v ≤ Y0) (h3 : Y0 ≤ X) :
    (m + 1) * Y ≤ X * Y0 := by
  have a1 : (m + 1) * Y ≤ (X + v) * Y := Nat.mul_le_mul_right _ (by omega)
  have a2 : v * Y ≤ v * X := Nat.mul_le_mul_left _ (by omega)
  have a3 : X * (Y + v) ≤ X * Y0 := Nat.mul_le_mul_left _ h2
  nlinarith

theorem lin2 {m Q I A M N k kp t s z b adj Y n X Y0 v : ℕ}
    (h1 : 2 * m + I + 2 * A ≤ Q + 2 + 2 * t + b + 2 * kp + 2 * k + adj + N + 6 * M)
    (h2 : adj + s ≤ k + z) (hY : m = Q + 2 + Y)
    (hn : N + n = 2 * I + 1) (hX : X + s = 3 + A + 3 * I + t + 3 * k + 2 * z)
    (hv : m + 1 + n = X + v) (hY0 : 1 + z + 2 * I + 3 * A + Y0 = t + b + 2 * kp + 6 * M) :
    Y + v ≤ Y0 := by

  omega

theorem lin2v {m I A N k t s z SR SX NS n X : ℕ} (h3 : 3 * k + 2 * z ≤ SR + SX + s)
    (h4 : m = 1 + A + NS + SR + N + I) (h5 : SX + t ≤ NS) (hn : N + n = 2 * I + 1)
    (hX : X + s = 3 + A + 3 * I + t + 3 * k + 2 * z) : X ≤ m + 1 + n := by
  omega

theorem lin2y {m Q I A M N k kp t s z b adj SR SX NS Y : ℕ}
    (h1 : 2 * m + I + 2 * A ≤ Q + 2 + 2 * t + b + 2 * kp + 2 * k + adj + N + 6 * M)
    (h2 : adj + s ≤ k + z) (h3 : 3 * k + 2 * z ≤ SR + SX + s)
    (h4 : m = 1 + A + NS + SR + N + I) (h5 : SX + t ≤ NS) (hY : m = Q + 2 + Y) :
    1 + z + 2 * I + 3 * A + Y ≤ t + b + 2 * kp + 6 * M := by
  omega

theorem lin2k {m Q I A M N k kp t s z b adj SR SX NS : ℕ}
    (h1 : 2 * m + I + 2 * A ≤ Q + 2 + 2 * t + b + 2 * kp + 2 * k + adj + N + 6 * M)
    (h2 : adj + s ≤ k + z) (h3 : 3 * k + 2 * z ≤ SR + SX + s)
    (h4 : m = 1 + A + NS + SR + N + I) (h5 : SX + t ≤ NS) (h9 : 3 ≤ A) (h10 : 1 ≤ M)
    (h11 : kp + z ≤ k) (h16 : b ≤ t) (h18 : 1 ≤ I) (hk : t + k + M < 2) : m ≤ Q + 1 := by
  have e1 : t = 0 := by omega
  have e2 : k = 0 := by omega
  have e3 : M = 1 := by omega
  subst e1 e2 e3
  omega

/-- **Case (ii)**, the integer inequality. -/
theorem case2 {m Q I A M N k kp t s z b adj SR SX NS K J : ℕ}
    (h1 : 2 * m + I + 2 * A ≤ Q + 2 + 2 * t + b + 2 * kp + 2 * k + adj + N + 6 * M)
    (h2 : adj + s ≤ k + z) (h3 : 3 * k + 2 * z ≤ SR + SX + s)
    (h4 : m = 1 + A + NS + SR + N + I) (h5 : SX + t ≤ NS) (h6 : 3 * M + kp ≤ 2 * A)
    (h7 : N ≤ 2 * I + 1) (h8 : A ≤ I + 2) (h9 : 3 ≤ A) (h10 : 1 ≤ M) (h11 : kp + z ≤ k)
    (h12 : s ≤ k + z) (h13 : s ≤ 3) (h14 : t ≤ 3) (h15 : b ≤ s) (h16 : b ≤ t) (h17 : 2 * z ≤ s)
    (h18 : 1 ≤ I) (hK : t + k + M ≤ K) (hJ : 5 * C2 K ≤ J) (hJ' : s = 3 → 6 * C2 K ≤ J) :
    m * (m - 1) ≤ (m + 1) * Q + J := by
  have hCm := C2_mono hK
  by_cases hY : m ≤ Q + 2
  · refine finish0 hY ?_
    by_cases hk : 2 ≤ t + k + M
    · left
      have : C2 2 ≤ C2 (t + k + M) := C2_mono hk
      have e : C2 2 = 1 := by decide
      clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
      omega
    · right
      exact lin2k h1 h2 h3 h4 h5 h9 h10 h11 h16 h18 (by omega)
  · obtain ⟨Y, hmY⟩ : ∃ Y, m = Q + 2 + Y := ⟨m - (Q + 2), by omega⟩
    have hY1 : 1 ≤ Y := by omega
    refine finish hmY ?_
    obtain ⟨n, hn⟩ : ∃ n, 2 * I + 1 = N + n := Nat.exists_eq_add_of_le h7
    obtain ⟨X, hX⟩ : ∃ X, 3 + A + 3 * I + t + 3 * k + 2 * z = s + X :=
      Nat.exists_eq_add_of_le (by omega)
    have hX' : X + s = 3 + A + 3 * I + t + 3 * k + 2 * z := by rw [hX, add_comm]
    have hy := lin2y h1 h2 h3 h4 h5 hmY
    obtain ⟨Y0, hY0⟩ : ∃ Y0, t + b + 2 * kp + 6 * M = 1 + z + 2 * I + 3 * A + Y0 :=
      Nat.exists_eq_add_of_le (by omega)
    obtain ⟨v, hv⟩ : ∃ v, m + 1 + n = X + v :=
      Nat.exists_eq_add_of_le (lin2v h3 h4 h5 hn.symm hX')
    have hYv := lin2 h1 h2 hmY hn.symm hX' hv hY0.symm
    have key := key2 h18 h9 h8 h10 h6 h17 h15 h16 h11 h12 h14 h13 hX' hY0.symm (by omega)
    have hYX : Y0 ≤ X := by omega
    have hmul := mono2 hv hYv hYX
    rw [mul_pred] at key
    clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 h15 h16 h17 h18 hy hX hX' hY0 hv hYv
    split at key
    · rename_i hs
      have := hJ' hs
      omega
    · omega

/-- The terms of the finite check of case (i). -/
def g1 (c d p q ti tj tk : ℕ) : ℕ :=
  2 + 2 * (ti + tj + tk) + (min ti c + min tj d + min tk ((c - p) + (d - q)))
    + p + q + 2 * c + 2 * d + (c - 1) + (d - 1)

def m1 (c d p q a ti tj tk : ℕ) : ℕ :=
  max 13 (1 + a + c + d + (c - p) + (d - q) + (ti + tj + tk) + c * (c + 1) / 2 + d * (d + 1) / 2)

def k5 (c d p q a ti tj tk : ℕ) : ℕ :=
  c + d + cond (Nat.ble 3 (c + ti + 1)) ti 0 + cond (Nat.ble 3 (d + tj + 1)) tj 0
    + cond (Nat.ble 3 (a + (c - p) + (d - q) + tk + 1)) tk 0

def k6 (c d p q a ti tj tk : ℕ) : ℕ :=
  cond (Nat.ble 2 c) c 0 + cond (Nat.ble 2 d) d 0
    + cond (Nat.ble 4 (c + ti + 1)) ti 0 + cond (Nat.ble 4 (d + tj + 1)) tj 0
    + cond (Nat.ble 4 (a + (c - p) + (d - q) + tk + 1)) tk 0

def row1 (mm Z K4 K5 K6 : ℕ) : Bool :=
  Nat.ble (2 * ((mm + 1) * Z + 2)) (4 * (K4 * (K4 - 1)) + K5 * (K5 - 1) + K6 * (K6 - 1))

/-- The finite check of case (i), for one `c` and `d`. -/
def chk1 (c d : ℕ) : Bool :=
  allN (c + 1) fun p => allN (d + 1) fun q => allN 9 fun a =>
    !((Nat.beq p c || Nat.beq q d) && Nat.ble p a && Nat.ble q a) ||
    allN 2 fun ti => allN 2 fun tj => allN 2 fun tk =>
      !(Nat.ble (m1 c d p q a ti tj tk + 3) (g1 c d p q ti tj tk)) ||
      row1 (m1 c d p q a ti tj tk) (g1 c d p q ti tj tk - (m1 c d p q a ti tj tk + 2))
        (ti + tj + tk + c + d) (k5 c d p q a ti tj tk) (k6 c d p q a ti tj tk)

theorem chk1_0 : allN 6 (chk1 0) = true := by decide +kernel
theorem chk1_1 : allN 6 (chk1 1) = true := by decide +kernel
theorem chk1_2 : allN 6 (chk1 2) = true := by decide +kernel
theorem chk1_3 : allN 6 (chk1 3) = true := by decide +kernel
theorem chk1_4 : allN 6 (chk1 4) = true := by decide +kernel
theorem chk1_5 : allN 6 (chk1 5) = true := by decide +kernel

theorem chk1_spec {c d p q a ti tj tk : ℕ} (hc : c < 6) (hd : d < 6) (hp : p ≤ c) (hq : q ≤ d)
    (ha : a < 9) (hpq : p = c ∨ q = d) (hpa : p ≤ a) (hqa : q ≤ a) (hti : ti < 2) (htj : tj < 2)
    (htk : tk < 2) (hZ : m1 c d p q a ti tj tk + 3 ≤ g1 c d p q ti tj tk) :
    2 * ((m1 c d p q a ti tj tk + 1) * (g1 c d p q ti tj tk - (m1 c d p q a ti tj tk + 2)) + 2)
      ≤ 4 * ((ti + tj + tk + c + d) * (ti + tj + tk + c + d - 1))
        + k5 c d p q a ti tj tk * (k5 c d p q a ti tj tk - 1)
        + k6 c d p q a ti tj tk * (k6 c d p q a ti tj tk - 1) := by
  have h0 : allN 6 (chk1 c) = true := by
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact chk1_0
    · exact chk1_1
    · exact chk1_2
    · exact chk1_3
    · exact chk1_4
    · exact chk1_5
  have h1 := or_spec (allN_spec (allN_spec (allN_spec (allN_spec h0 d hd) p (by omega)) q
    (by omega)) a ha) (by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]
    exact ⟨⟨hpq, hpa⟩, hqa⟩)
  have h2 := or_spec (allN_spec (allN_spec (allN_spec h1 ti hti) tj htj) tk htk) (by
    simp only [Nat.ble_eq]; exact hZ)
  exact Nat.le_of_ble_eq_true h2

end Wilf.Nog
