module

public import Wilf.Nog9

@[expose] public section

/-!
# Staircases in `ℕⁿ`: lines, tops, heights, maximal elements (bridge for `e = 5`)

A staircase is a finite divisor-closed set `T ⊆ ℕⁿ` that contains `0` and the unit vectors.
For embedding dimension `e = 5` we use `n = 4` (`V4`, `Stair4`). The definitions follow the
`e = 4` files `Wilf/Stair.lean` (`ln`, `ht`, `mx`), `Wilf/StairPay.lean` (`tv`, here `top`),
`Wilf/StairRed.lean` (`wt`, `Qh`, here `Q`, `Dst`, `reflect`) and `Wilf/Nog4.lean` (`mu`, `Kv`,
`J`, `dst_ge_J`), with lines written by `Function.update` instead of the three-coordinate `pt`.

Main results of this file:
* `StairN.reflect`: `(n + 1) ∑ w(u) + ∑_u ∑_l (M - w(top_l u)) = n m M`;
* `StairN.dst_ge_J`: `(m + 1) Q + J_r ≤ ∑_u ∑_l (M - w(top_l u))` if all weights are `≥ m + 1`,
  all weights of `T` are `≤ M`, and the weight is injective on the maximal elements.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Wilf

/-- Exponent vectors in `n` variables. -/
abbrev VN (n : ℕ) := Fin n → ℕ

/-- Exponent vectors in four variables (embedding dimension 5). -/
abbrev V4 := VN 4

/-- A staircase in `ℕⁿ`: a finite divisor-closed set that contains `0` and the unit vectors. -/
structure StairN (n : ℕ) where
  T : Finset (VN n)
  zero : (0 : VN n) ∈ T
  down : ∀ {u v : VN n}, u ∈ T → v ≤ u → v ∈ T
  unit : ∀ l : Fin n, Function.update (0 : VN n) l 1 ∈ T

/-- Staircases in `ℕ⁴` (embedding dimension 5). -/
abbrev Stair4 := StairN 4

namespace StairN

variable {n : ℕ} (S : StairN n)

theorem update_le_self {u : VN n} {l : Fin n} {a : ℕ} (ha : a ≤ u l) :
    Function.update u l a ≤ u := by
  intro i
  by_cases hi : i = l
  · subst hi; rw [Function.update_self]; exact ha
  · rw [Function.update_of_ne hi]

theorem le_update_self {u : VN n} {l : Fin n} {a : ℕ} (ha : u l ≤ a) :
    u ≤ Function.update u l a := by
  intro i
  by_cases hi : i = l
  · subst hi; rw [Function.update_self]; exact ha
  · rw [Function.update_of_ne hi]

theorem update_mono {u : VN n} {l : Fin n} {a b : ℕ} (hab : a ≤ b) :
    Function.update u l a ≤ Function.update u l b := by
  intro i
  by_cases hi : i = l
  · subst hi; rw [Function.update_self, Function.update_self]; exact hab
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-! ## Lines and their ends -/

/-- A strict bound for all coordinates. -/
def bd : ℕ := S.T.sup (fun u => ∑ i, u i) + 1

theorem lt_bd {u : VN n} (hu : u ∈ S.T) (i : Fin n) : u i < S.bd := by
  have h1 : ∑ l, u l ≤ S.T.sup fun u => ∑ l, u l := le_sup (f := fun u : VN n => ∑ l, u l) hu
  have h2 : u i ≤ ∑ l, u l := single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold bd; omega

/-- The number of points of `T` on the line through `u` in direction `l`. -/
def ln (l : Fin n) (u : VN n) : ℕ :=
  ((range S.bd).filter fun x => Function.update u l x ∈ S.T).card

theorem ln_update (l : Fin n) (u : VN n) (a : ℕ) : S.ln l (Function.update u l a) = S.ln l u := by
  simp only [ln, Function.update_idem]

theorem lt_ln {l : Fin n} {u : VN n} {x : ℕ} : x < S.ln l u ↔ Function.update u l x ∈ S.T := by
  have key : ((range S.bd).filter fun x => Function.update u l x ∈ S.T) = range (S.ln l u) := by
    have hsub : ∀ N, ∀ s : Finset ℕ, (∀ a ∈ s, ∀ b, b ≤ a → b ∈ s) → s.card = N →
        s = range N := by
      intro N s hs hN
      have h1 : s ⊆ range N := by
        intro a ha
        have : range (a + 1) ⊆ s := fun b hb => hs a ha b (by
          have := mem_range.1 hb; omega)
        have := card_le_card this
        rw [card_range, hN] at this
        exact mem_range.2 (by omega)
      exact eq_of_subset_of_card_le h1 (by rw [card_range, hN])
    refine hsub _ _ ?_ rfl
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 ha1; omega),
      S.down ha2 (update_mono hb)⟩
  constructor
  · intro hx
    have : x ∈ (range S.bd).filter fun x => Function.update u l x ∈ S.T := by
      rw [key]; exact mem_range.2 hx
    exact (mem_filter.1 this).2
  · intro hx
    have hb := S.lt_bd hx l
    rw [Function.update_self] at hb
    have : x ∈ (range S.bd).filter fun x => Function.update u l x ∈ S.T :=
      mem_filter.2 ⟨mem_range.2 hb, hx⟩
    rw [key] at this
    exact mem_range.1 this

theorem coord_lt_ln {u : VN n} (hu : u ∈ S.T) (l : Fin n) : u l < S.ln l u := by
  rw [S.lt_ln, Function.update_eq_self]; exact hu

/-- The end `top_l(u)` of the line through `u` in direction `l`. -/
def top (l : Fin n) (u : VN n) : VN n := Function.update u l (S.ln l u - 1)

theorem top_self (l : Fin n) (u : VN n) : S.top l u l = S.ln l u - 1 := Function.update_self _ _ _

theorem top_ne {l i : Fin n} (h : i ≠ l) (u : VN n) : S.top l u i = u i :=
  Function.update_of_ne h _ _

theorem top_update (l : Fin n) (u : VN n) (a : ℕ) :
    S.top l (Function.update u l a) = S.top l u := by
  unfold top; rw [S.ln_update, Function.update_idem]

theorem top_mem {u : VN n} (hu : u ∈ S.T) (l : Fin n) : S.top l u ∈ S.T ∧ u ≤ S.top l u := by
  have h1 := S.coord_lt_ln hu l
  exact ⟨S.lt_ln.1 (by omega), le_update_self (by omega)⟩

/-- The point after the end of a line is not in `T`. -/
theorem top_succ_not_mem {u : VN n} (hu : u ∈ S.T) (l : Fin n) :
    Function.update (S.top l u) l (S.top l u l + 1) ∉ S.T := by
  intro h
  have h1 := S.coord_lt_ln hu l
  rw [S.top_self, top, Function.update_idem, ← S.lt_ln] at h
  omega

/-! ## Heights and maximal elements -/

/-- The height: the longest way up from `u` inside `T`. -/
def ht (u : VN n) : ℕ := (S.T.filter fun v => u ≤ v).sup fun v => ∑ l, (v l - u l)

theorem le_ht {u v : VN n} (hv : v ∈ S.T) (huv : u ≤ v) : ∑ l, (v l - u l) ≤ S.ht u :=
  le_sup (f := fun v : VN n => ∑ l, (v l - u l)) (mem_filter.2 ⟨hv, huv⟩)

theorem exists_ht {u : VN n} (hu : u ∈ S.T) :
    ∃ v ∈ S.T, u ≤ v ∧ ∑ l, (v l - u l) = S.ht u := by
  obtain ⟨v, hv, hvs⟩ := exists_mem_eq_sup (S.T.filter fun v => u ≤ v)
    ⟨u, mem_filter.2 ⟨hu, le_refl u⟩⟩ fun v => ∑ l, (v l - u l)
  exact ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2, hvs.symm⟩

/-- The maximal elements `Max`. -/
def mx : Finset (VN n) := S.T.filter fun t => ∀ v ∈ S.T, t ≤ v → v = t

theorem mem_mx {t : VN n} : t ∈ S.mx ↔ t ∈ S.T ∧ ∀ v ∈ S.T, t ≤ v → v = t := by simp [mx]

theorem ht_eq_zero_of_mx {u : VN n} (hu : u ∈ S.mx) : S.ht u = 0 := by
  obtain ⟨h1, h2⟩ := S.mem_mx.1 hu
  obtain ⟨v, hv, huv, hvs⟩ := S.exists_ht h1
  have := h2 v hv huv
  subst this
  rw [← hvs]
  exact sum_eq_zero fun l _ => by omega

theorem ht_pos_of_not_mx {u : VN n} (hu : u ∈ S.T) (hn : u ∉ S.mx) : 1 ≤ S.ht u := by
  rw [mem_mx] at hn
  push Not at hn
  obtain ⟨v, hv, huv, hne⟩ := hn hu
  refine le_trans ?_ (S.le_ht hv huv)
  by_contra hlt
  apply hne
  have h0 : ∑ l, (v l - u l) = 0 := by omega
  funext l
  have h1 : v l - u l = 0 := (sum_eq_zero_iff.1 h0) l (mem_univ l)
  have h2 : u l ≤ v l := huv l
  omega

theorem top_of_mx {t : VN n} (ht : t ∈ S.mx) (l : Fin n) : S.top l t = t := by
  obtain ⟨h1, h2⟩ := S.mem_mx.1 ht
  obtain ⟨h3, h4⟩ := S.top_mem h1 l
  exact h2 _ h3 h4

/-- A maximal element has no successor in `T`. -/
theorem succ_not_mem_of_mx {t : VN n} (ht : t ∈ S.mx) (l : Fin n) :
    Function.update t l (t l + 1) ∉ S.T := by
  intro hl
  have := (S.mem_mx.1 ht).2 _ hl (le_update_self (Nat.le_succ _))
  have := congrFun this l
  rw [Function.update_self] at this
  omega

/-- The `l`-lines end at `t ∈ T` only if `t + e_l ∉ T`, and then `t` is the end of the
`t_l + 1` points below it on its `l`-line. -/
theorem card_top_eq_ite {t : VN n} (htT : t ∈ S.T) (l : Fin n) :
    (S.T.filter fun u => S.top l u = t).card
      = if Function.update t l (t l + 1) ∈ S.T then 0 else t l + 1 := by
  by_cases hl : Function.update t l (t l + 1) ∈ S.T
  · rw [ite_eq_left hl, card_eq_zero, filter_eq_empty_iff]
    intro u hu he
    rw [← he] at hl
    exact S.top_succ_not_mem hu l hl
  rw [ite_eq_right hl]
  have hln : S.ln l t = t l + 1 := by
    have h1 := S.coord_lt_ln htT l
    have h2 : ¬ (t l + 1 < S.ln l t) := fun h => hl (S.lt_ln.1 h)
    omega
  have htop : S.top l t = t := by
    unfold top; rw [hln, Nat.add_sub_cancel, Function.update_eq_self]
  rw [← card_range (t l + 1)]
  refine card_nbij' (fun u => u l) (fun x => Function.update t l x) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨huT, hu2⟩ := mem_filter.1 (mem_coe.1 hu)
    have hle : u l ≤ S.top l u l := (S.top_mem huT l).2 l
    rw [hu2] at hle
    simp only [coe_range, Set.mem_Iio]
    omega
  · intro x hx
    simp only [coe_range, Set.mem_Iio] at hx
    have hmem : Function.update t l x ∈ S.T := S.down htT (update_le_self (by omega))
    refine mem_coe.2 (mem_filter.2 ⟨hmem, ?_⟩)
    rw [S.top_update, htop]
  · intro u hu
    obtain ⟨-, hu2⟩ := mem_filter.1 (mem_coe.1 hu)
    show Function.update t l (u l) = u
    funext i
    by_cases hi : i = l
    · subst hi; rw [Function.update_self]
    · rw [Function.update_of_ne hi, ← hu2, S.top_ne hi]
  · intro x _
    exact Function.update_self _ _ _

/-- A maximal element is the end of exactly `t_l + 1` lines in direction `l`. -/
theorem card_top_eq {t : VN n} (ht : t ∈ S.mx) (l : Fin n) :
    (S.T.filter fun u => S.top l u = t).card = t l + 1 := by
  rw [S.card_top_eq_ite (S.mem_mx.1 ht).1 l, ite_eq_right (S.succ_not_mem_of_mx ht l)]

/-! ## The multiplicities `μ`, the counts `K_v`, the layer cake `J` and `Q` -/

/-- The multiplicity of `t` as a line end: `μ(t) = ∑ (t_l + 1)` over the `l` with
`t + e_l ∉ T`. -/
def mu (t : VN n) : ℕ :=
  ∑ l ∈ univ.filter (fun l => Function.update t l (t l + 1) ∉ S.T), (t l + 1)

/-- For a maximal element all directions count (this is the `e = 4` definition of `mu`). -/
theorem mu_of_mx {t : VN n} (ht : t ∈ S.mx) : S.mu t = ∑ l, (t l + 1) := by
  unfold mu
  rw [filter_true_of_mem]
  intro l _
  exact S.succ_not_mem_of_mx ht l

/-- **Line ends with multiplicity**: `∑_u ∑_l F(top_l u) = ∑_{t ∈ T} μ(t) F(t)`. -/
theorem sum_top_eq (F : VN n → ℕ) :
    ∑ u ∈ S.T, ∑ l, F (S.top l u) = ∑ t ∈ S.T, S.mu t * F t := by
  rw [sum_comm]
  have hmaps : ∀ l : Fin n, ∀ u ∈ S.T, S.top l u ∈ S.T := fun l u hu => (S.top_mem hu l).1
  have : ∀ l : Fin n, ∑ u ∈ S.T, F (S.top l u)
      = ∑ t ∈ S.T, (if Function.update t l (t l + 1) ∈ S.T then 0 else t l + 1) * F t := by
    intro l
    rw [← sum_fiberwise_of_maps_to (hmaps l)]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, smul_eq_mul,
      S.card_top_eq_ite ht l]
  rw [sum_congr rfl fun l _ => this l, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold mu
  rw [sum_mul, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- `∑_{t ∈ T} μ(t) = n m`: every point is on `n` lines. -/
theorem sum_mu : ∑ t ∈ S.T, S.mu t = n * S.T.card := by
  have := S.sum_top_eq fun _ => 1
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [← this, Nat.mul_comm]

/-- The number of maximal elements of multiplicity at least `v`. -/
def Kv (v : ℕ) : ℕ := (S.mx.filter fun t => v ≤ S.mu t).card

/-- The layer cake sum over `v ∈ [1, r)`. -/
def Jr (r : ℕ) : ℕ := ∑ v ∈ Ico 1 r, Stair.C2 (S.Kv v)

/-- The layer cake sum with the range `v = 1, ..., 6` of the `e = 4` files. -/
def J : ℕ := S.Jr 7

/-- The full layer cake sum `∑_{v ≥ 1} C(K_v, 2)` (all terms with `v > max μ` vanish). -/
def Jfull : ℕ := S.Jr (S.mx.sup S.mu + 1)

theorem Kv_eq_zero {v : ℕ} (hv : S.mx.sup S.mu < v) : S.Kv v = 0 := by
  unfold Kv
  rw [card_eq_zero, filter_eq_empty_iff]
  intro t ht hle
  have := le_sup (f := S.mu) ht
  omega

/-- Every truncation of the layer cake sum is at most the full sum. -/
theorem Jr_le_Jfull (r : ℕ) : S.Jr r ≤ S.Jfull := by
  unfold Jfull Jr
  rw [← sum_filter_add_sum_filter_not (Ico 1 r) (fun v => v < S.mx.sup S.mu + 1)]
  have h0 : ∑ v ∈ (Ico 1 r).filter (fun v => ¬ v < S.mx.sup S.mu + 1), Stair.C2 (S.Kv v) = 0 :=
    sum_eq_zero fun v hv => by
      rw [S.Kv_eq_zero (by have := (mem_filter.1 hv).2; omega)]; rfl
  rw [h0, add_zero]
  refine sum_le_sum_of_subset fun v hv => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hv
  exact mem_Ico.2 ⟨(mem_Ico.1 h1).1, h2⟩

/-- The total height of the line ends: `Q = ∑_u ∑_l ht(top_l u)`. -/
def Q : ℕ := ∑ u ∈ S.T, ∑ l, S.ht (S.top l u)

/-- `Q = ∑_{t ∈ T} μ(t) ht(t)`. -/
theorem Q_eq_sum_mu : S.Q = ∑ t ∈ S.T, S.mu t * S.ht t := S.sum_top_eq S.ht

/-! ## Weights, distances of the line ends, reflection -/

/-- The weight of a vector. -/
def wt (p : Fin n → ℕ) (u : VN n) : ℕ := ∑ i, u i * p i

theorem wt_update (p : Fin n → ℕ) (u : VN n) (l : Fin n) (a : ℕ) :
    wt p (Function.update u l a) + u l * p l = wt p u + a * p l := by
  unfold wt
  rw [← add_sum_erase _ _ (mem_univ l),
    ← add_sum_erase (a := l) _ (fun j => u j * p j) (mem_univ l)]
  have : ∑ j ∈ univ.erase l, Function.update u l a j * p j = ∑ j ∈ univ.erase l, u j * p j :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  omega

theorem wt_zero (p : Fin n → ℕ) : wt p (0 : VN n) = 0 := by simp [wt]

/-- The weight of `a e_l`. -/
theorem wt_axis (p : Fin n → ℕ) (l : Fin n) (a : ℕ) :
    wt p (Function.update (0 : VN n) l a) = a * p l := by
  have h := wt_update p (0 : VN n) l a
  rw [wt_zero, Pi.zero_apply, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h
  exact h

theorem wt_top {p : Fin n → ℕ} {u : VN n} (hu : u ∈ S.T) (l : Fin n) :
    wt p (S.top l u) = wt p u + (S.top l u l - u l) * p l := by
  have h1 := wt_update p u l (S.ln l u - 1)
  have h2 : u l ≤ S.top l u l := (S.top_mem hu l).2 l
  rw [S.top_self] at h2 ⊢
  have h3 : (S.ln l u - 1 - u l) * p l + u l * p l = (S.ln l u - 1) * p l := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2]
  unfold top
  omega

/-- The distances `M - w(top_l u)` of the line ends, summed over `u ∈ T` and all directions. -/
def Dst (p : Fin n → ℕ) (M : ℕ) : ℕ := ∑ u ∈ S.T, ∑ l, (M - wt p (S.top l u))

/-- The exact form `∑_u ∑_l s(top_l u) = ∑_{t ∈ T} μ(t) s(t)` with `s(t) = M - w(t)`. -/
theorem dst_eq_sum_mu (p : Fin n → ℕ) (M : ℕ) :
    S.Dst p M = ∑ t ∈ S.T, S.mu t * (M - wt p t) :=
  S.sum_top_eq fun t => M - wt p t

/-- Reflection on the lines in direction `l`. -/
theorem sum_coord_reflect (l : Fin n) : ∑ u ∈ S.T, u l = ∑ u ∈ S.T, (S.top l u l - u l) := by
  have := sum_reflect_eq S.T l (fun _ => 0) (fun u => S.top l u l) (fun _ _ => rfl)
    (fun u a => by simp only [S.top_update]) (fun _ _ => Nat.zero_le _)
    (fun u hu => (S.top_mem hu l).2 l) (fun u hu a _ ha => by
      refine S.down (S.top_mem hu l).1 fun i => ?_
      by_cases hi : i = l
      · subst hi; rw [Function.update_self]; exact ha
      · rw [Function.update_of_ne hi, S.top_ne hi])
  simpa using this

/-- **Reflection**: `(n + 1) ∑ w + ∑_u ∑_l (M - w(top_l u)) = n m M`. -/
theorem reflect {p : Fin n → ℕ} {M : ℕ} (hM : ∀ u ∈ S.T, wt p u ≤ M) :
    (n + 1) * ∑ u ∈ S.T, wt p u + S.Dst p M = n * (S.T.card * M) := by
  have hD : S.Dst p M + ∑ u ∈ S.T, ∑ l, wt p (S.top l u) = n * (S.T.card * M) := by
    unfold Dst
    rw [← sum_add_distrib]
    have e3 : ∀ u ∈ S.T, ∑ l, (M - wt p (S.top l u)) + ∑ l, wt p (S.top l u) = n * M :=
      fun u hu => by
        rw [← sum_add_distrib, sum_congr rfl fun l _ =>
          Nat.sub_add_cancel (hM _ (S.top_mem hu l).1), sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    rw [sum_congr rfl e3, sum_const, smul_eq_mul]
    ring
  have hW : ∑ u ∈ S.T, ∑ l, wt p (S.top l u) = (n + 1) * ∑ u ∈ S.T, wt p u := by
    rw [sum_congr rfl fun u hu => sum_congr rfl fun l _ => S.wt_top hu l]
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_sum, sum_comm (s := S.T)]
    have : ∑ l : Fin n, ∑ u ∈ S.T, (S.top l u l - u l) * p l = ∑ u ∈ S.T, wt p u := by
      unfold wt
      rw [sum_comm (s := S.T)]
      exact sum_congr rfl fun l _ => by rw [← sum_mul, ← S.sum_coord_reflect l, sum_mul]
    rw [this]
    ring
  omega

/-! ## The lower bound `(m + 1) Q + J ≤ ∑ (M - w(top))` -/

theorem wt_ht {p : Fin n → ℕ} {M m : ℕ} (hp : ∀ i, m + 1 ≤ p i) (hM : ∀ u ∈ S.T, wt p u ≤ M)
    {u : VN n} (hu : u ∈ S.T) : (m + 1) * S.ht u ≤ M - wt p u := by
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

theorem sum_ge_C2 {α : Type*} (X : Finset α) (s : α → ℕ) (hs : Set.InjOn s X) :
    Stair.C2 X.card ≤ ∑ t ∈ X, s t := by
  classical
  rw [← sum_image (f := fun y => y) hs, ← card_image_of_injOn hs]
  generalize X.image s = Y
  induction Y using Finset.induction_on_max with
  | empty => simp [Stair.C2]
  | insert a Y ha ih =>
    have hn : a ∉ Y := fun h => lt_irrefl _ (ha a h)
    rw [card_insert_of_notMem hn, sum_insert hn, Stair.C2_succ]
    have : Y.card ≤ a := by
      have : Y ⊆ range a := fun x hx => mem_range.2 (ha x hx)
      simpa using card_le_card this
    omega

/-- **The staircase bound**: heights plus the layer cake bound the distances of the line ends:
`(m + 1) Q + J_r ≤ ∑_u ∑_l (M - w(top_l u))`, for every truncation `r`. -/
theorem dst_ge_J {p : Fin n → ℕ} {M : ℕ} (hp : ∀ i, S.T.card + 1 ≤ p i)
    (hM : ∀ u ∈ S.T, wt p u ≤ M)
    (hinj : ∀ u ∈ S.mx, ∀ v ∈ S.mx, wt p u = wt p v → u = v) (r : ℕ) :
    (S.T.card + 1) * S.Q + S.Jr r ≤ S.Dst p M := by
  set s : VN n → ℕ := fun t => M - wt p t with hs
  have hsi : ∀ u ∈ S.mx, ∀ v ∈ S.mx, s u = s v → u = v := fun u hu v hv he => by
    refine hinj u hu v hv ?_
    have b1 := hM u (S.mem_mx.1 hu).1
    have b2 := hM v (S.mem_mx.1 hv).1
    simp only [hs] at he
    omega
  have hstep : ∀ u ∈ S.T, ∀ l, (S.T.card + 1) * S.ht (S.top l u)
      + (if S.top l u ∈ S.mx then s (S.top l u) else 0) ≤ M - wt p (S.top l u) := by
    intro u hu l
    by_cases hm : S.top l u ∈ S.mx
    · rw [ite_eq_left hm, S.ht_eq_zero_of_mx hm]
      simp only [hs]; omega
    · rw [ite_eq_right hm]
      have := S.wt_ht hp hM (S.top_mem hu l).1
      omega
  have hsum := sum_le_sum fun u hu => sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin n))) =>
    hstep u hu l
  simp only [sum_add_distrib] at hsum
  have e1 : ∑ u ∈ S.T, ∑ l : Fin n, (S.T.card + 1) * S.ht (S.top l u)
      = (S.T.card + 1) * S.Q := by
    unfold Q
    rw [mul_sum]
    exact sum_congr rfl fun u _ => (mul_sum _ _ _).symm
  have e2 : ∑ u ∈ S.T, ∑ l : Fin n, (if S.top l u ∈ S.mx then s (S.top l u) else 0)
      = ∑ t ∈ S.mx, S.mu t * s t := by
    rw [sum_comm]
    have : ∀ l : Fin n, ∑ u ∈ S.T, (if S.top l u ∈ S.mx then s (S.top l u) else 0)
        = ∑ t ∈ S.mx, (t l + 1) * s t := by
      intro l
      rw [← sum_filter]
      have hmaps : ∀ u ∈ S.T.filter fun u => S.top l u ∈ S.mx, S.top l u ∈ S.mx :=
        fun u hu => (mem_filter.1 hu).2
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun t ht => ?_
      rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, smul_eq_mul]
      congr 1
      rw [← S.card_top_eq ht l, filter_filter]
      congr 1
      refine filter_congr fun u _ => ?_
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ ht, h⟩
    rw [sum_congr rfl fun l _ => this l, sum_comm]
    exact sum_congr rfl fun t ht => by rw [S.mu_of_mx ht, sum_mul]
  rw [e1, e2] at hsum
  have e3 : S.Jr r ≤ ∑ t ∈ S.mx, S.mu t * s t := by
    unfold Jr
    have a1 : ∀ v ∈ Ico 1 r, Stair.C2 (S.Kv v) ≤ ∑ t ∈ S.mx, if v ≤ S.mu t then s t else 0 := by
      intro v _
      rw [← sum_filter]
      refine sum_ge_C2 _ _ fun t ht u hu he => ?_
      exact hsi t (mem_filter.1 (mem_coe.1 ht)).1 u (mem_filter.1 (mem_coe.1 hu)).1 he
    refine (sum_le_sum a1).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have : (Ico 1 r).filter (fun v => v ≤ S.mu t) ⊆ Ico 1 (S.mu t + 1) := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_Ico.2 ⟨(mem_Ico.1 h1).1, by omega⟩
    have := card_le_card this
    simpa using this
  have e4 : S.Dst p M = ∑ u ∈ S.T, ∑ l, (M - wt p (S.top l u)) := rfl
  omega

/-! ## Tiles -/

/-- `T` is a set of representatives modulo `m` for the weights `p`: two points of `T` with
congruent weights are equal, and every vector is congruent to a point of `T`. -/
structure Tile (S : StairN n) (p : Fin n → ℕ) (m : ℕ) : Prop where
  inj : ∀ u ∈ S.T, ∀ v ∈ S.T, wt p u % m = wt p v % m → u = v
  rep : ∀ u : VN n, ∃ v ∈ S.T, wt p v % m = wt p u % m

end StairN

end Wilf
