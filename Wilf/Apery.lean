module

public import Wilf.TypeBound

/-!
# The Apéry set, column heights, and a degree criterion for Wilf's inequality

Write `m` for the multiplicity and `c = q m - ρ` with `0 ≤ ρ < m`. For an Apéry element `x`
let `d x = ⌈(c - x)/m⌉` (0 if `x ≥ c`): the number of elements of `L` in the class of `x`.
Let `D` be the set of decomposable Apéry elements, so `m = e + |D|`.

* `wilf_of_sum`: Wilf's inequality follows from `q |D| ≤ e ∑_{x ≠ 0} d x + ρ`.
* `key_ineq`: if `w = x + y` in `D` then `q + d w ≤ d x + d y + df w`, with `∑ df ≤ ρ`.
* `wilf_of_decomp`: the degree criterion.

`key_ineq` and `sum_df_le`: Eliahou, arXiv:1909.03699, Lemma 3.15 and Corollary 3.21.
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- Apéry elements with respect to the multiplicity. -/
def IsAp (w : ℕ) : Prop := w ∈ S ∧ ∀ s, s ∈ S → s + S.mult ≠ w

theorem IsAp.lt {w : ℕ} (h : S.IsAp w) : w < S.cond + S.mult := by
  by_contra hw
  exact h.2 (w - S.mult) (S.mem_of_cond_le (by omega)) (by omega)

open Classical in
/-- The Apéry set. -/
noncomputable def ap : Finset ℕ := (range (S.cond + S.mult)).filter S.IsAp

@[simp] theorem mem_ap {w : ℕ} : w ∈ S.ap ↔ S.IsAp w := by
  simp only [ap, mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => IsAp.lt S h

variable {S} in
theorem IsAp.of_add {a b : ℕ} (h : S.IsAp (a + b)) (ha : a ∈ S) (hb : b ∈ S) : S.IsAp a :=
  ⟨ha, fun s hs hsm => h.2 (s + b) (add_mem hs hb) (by omega)⟩

theorem isAp_zero : S.IsAp 0 := ⟨S.zero_mem, fun s _ h => by have := S.mult_pos; omega⟩

theorem mul_mult_mem (t : ℕ) : t * S.mult ∈ S := by
  have := S.carrier.nsmul_mem S.mult_mem t
  rw [smul_eq_mul] at this
  exact this

variable {S} in
theorem IsAp.eq_of_add {w t v : ℕ} (hw : w ∈ S) (hv : S.IsAp v) (h : v = w + t * S.mult) :
    t = 0 := by
  by_contra ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  refine hv.2 (w + n * S.mult) (add_mem hw (S.mul_mult_mem n)) ?_
  rw [h, Nat.succ_mul]; omega

variable {S} in
theorem IsAp.inj {w v : ℕ} (hw : S.IsAp w) (hv : S.IsAp v) (h : w % S.mult = v % S.mult) :
    w = v := by
  wlog hle : w ≤ v generalizing w v
  · exact (this hv hw h.symm (by omega)).symm
  · have h1 : (v - w) % S.mult = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h1
    have ht' : v = w + t * S.mult := by rw [Nat.mul_comm] at ht; omega
    have := IsAp.eq_of_add hw.1 hv ht'
    rw [this, Nat.zero_mul] at ht'
    omega

theorem exists_ap {n : ℕ} (hn : n ∈ S) : ∃ w t, S.IsAp w ∧ n = w + t * S.mult := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : S.IsAp n
    · exact ⟨n, 0, h, by simp⟩
    · have : ∃ s, s ∈ S ∧ s + S.mult = n := by
        by_contra hcon
        push Not at hcon
        exact h ⟨hn, hcon⟩
      obtain ⟨s, hs, hsm⟩ := this
      have := S.mult_pos
      obtain ⟨w, t, hw, ht⟩ := ih s (by omega) hs
      exact ⟨w, t + 1, hw, by rw [Nat.succ_mul]; omega⟩

theorem card_ap : S.ap.card = S.mult := by
  classical
  have hm := S.mult_pos
  apply le_antisymm
  · have := card_le_card_of_injOn (s := S.ap) (t := range S.mult) (fun w => w % S.mult)
      (fun w _ => by simpa using Nat.mod_lt _ hm)
      (fun w hw v hv h => IsAp.inj (S.mem_ap.1 hw) (S.mem_ap.1 hv) h)
    simpa using this
  · have hmem : ∀ i, S.cond * S.mult + i ∈ S := fun i => S.mem_of_cond_le (by nlinarith)
    choose w t hw ht using fun i => S.exists_ap (hmem i)
    have hmod : ∀ i, i < S.mult → w i % S.mult = i := by
      intro i hi
      have h1 : (w i + t i * S.mult) % S.mult = (S.cond * S.mult + i) % S.mult := by rw [ht i]
      rw [Nat.add_mul_mod_self_right, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi] at h1
      exact h1
    have := card_le_card_of_injOn (s := range S.mult) (t := S.ap) w
      (fun i _ => by simpa using hw i)
      (fun i hi j hj h => by
        have h1 := hmod i (by simpa using hi)
        have h2 := hmod j (by simpa using hj)
        rw [← h1, ← h2, h])
    simpa using this

open Classical in
/-- The decomposable Apéry elements. -/
noncomputable def decs : Finset ℕ := S.ap.filter fun w => w ≠ 0 ∧ ¬ S.IsPrim w

theorem mem_decs {w : ℕ} : w ∈ S.decs ↔ S.IsAp w ∧ w ≠ 0 ∧ ¬ S.IsPrim w := by
  simp [decs]

theorem IsPrim.isAp {p : ℕ} (hp : S.IsPrim p) (hne : p ≠ S.mult) : S.IsAp p := by
  refine ⟨hp.1, fun s hs hsm => ?_⟩
  have := S.mult_pos
  rcases hp.2.2 s S.mult hs S.mult_mem hsm with h | h <;> omega

variable {S} in
theorem IsAp.ne_mult {w : ℕ} (hw : S.IsAp w) : w ≠ S.mult := fun h =>
  hw.2 0 S.zero_mem (by omega)

/-- `m = e + |D|`. -/
theorem embDim_add_card_decs : S.embDim + S.decs.card = S.mult := by
  classical
  have h1 : S.ap = insert 0 (S.prims.erase S.mult ∪ S.decs) := by
    ext w
    simp only [mem_ap, mem_insert, mem_union, mem_erase, mem_prims, mem_decs]
    constructor
    · intro hw
      by_cases h0 : w = 0
      · exact Or.inl h0
      · by_cases hp : S.IsPrim w
        · exact Or.inr (Or.inl ⟨hw.ne_mult, hp⟩)
        · exact Or.inr (Or.inr ⟨hw, h0, hp⟩)
    · rintro (rfl | ⟨h, hp⟩ | ⟨h, -⟩)
      · exact S.isAp_zero
      · exact IsPrim.isAp S hp h
      · exact h
  have h2 : Disjoint (S.prims.erase S.mult) S.decs := by
    rw [disjoint_left]
    intro x hx hx'
    exact (S.mem_decs.1 hx').2.2 (S.mem_prims.1 (mem_of_mem_erase hx))
  have h3 : 0 ∉ S.prims.erase S.mult ∪ S.decs := by
    simp only [mem_union, mem_erase, mem_prims, mem_decs, not_or]
    exact ⟨fun h => h.2.2.1 rfl, fun h => h.2.1 rfl⟩
  have h4 := S.card_ap
  rw [h1, card_insert_of_notMem h3, card_union_of_disjoint h2,
    card_erase_of_mem (S.mem_prims.2 S.isPrim_mult)] at h4
  have := S.embDim_pos
  unfold embDim at *
  omega

/-- The column height `⌈(c - x)/m⌉`, with value 0 for `x ≥ c`. -/
noncomputable def d (x : ℕ) : ℕ := (S.cond - x + (S.mult - 1)) / S.mult

theorem d_spec (x : ℕ) : S.cond - x ≤ S.d x * S.mult ∧ S.d x * S.mult < S.cond - x + S.mult := by
  have hm := S.mult_pos
  have h1 := Nat.div_mul_le_self (S.cond - x + (S.mult - 1)) S.mult
  have h2 := Nat.lt_div_mul_add (a := S.cond - x + (S.mult - 1)) hm
  unfold d
  omega

theorem d_pos {x : ℕ} (hx : x < S.cond) : 0 < S.d x := by
  have := (S.d_spec x).1
  by_contra h
  have h0 : S.d x = 0 := by omega
  rw [h0, Nat.zero_mul] at this
  omega

theorem d_eq_zero {x : ℕ} (hx : S.cond ≤ x) : S.d x = 0 := by
  have := (S.d_spec x).2
  by_contra hne
  have : 1 * S.mult ≤ S.d x * S.mult := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `q = ⌈c/m⌉`. -/
noncomputable def q : ℕ := S.d 0

/-- `ρ = q m - c`. -/
noncomputable def rho : ℕ := S.q * S.mult - S.cond

theorem q_mul : S.q * S.mult = S.cond + S.rho := by
  have := (S.d_spec 0).1
  unfold rho q
  omega

theorem rho_lt : S.rho < S.mult := by
  have := S.d_spec 0
  unfold rho q
  omega

/-- Column heights add up to at most `|L|` (in fact exactly). -/
theorem sum_d_le : ∑ x ∈ S.ap, S.d x ≤ S.left.card := by
  classical
  have h := card_le_card_of_injOn (s := S.ap.sigma fun x => range (S.d x)) (t := S.left)
    (fun a => a.1 + a.2 * S.mult) ?_ ?_
  · simpa [card_sigma] using h
  · rintro ⟨x, t⟩ ha
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_ap, mem_range] at ha
    obtain ⟨hx, ht⟩ := ha
    have h1 := S.d_spec x
    have h2 : (t + 1) * S.mult ≤ S.d x * S.mult := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at h2
    simp only [mem_coe, mem_left]
    exact ⟨by omega, add_mem hx.1 (S.mul_mult_mem t)⟩
  · rintro ⟨x, t⟩ ha ⟨y, u⟩ hb hab
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_ap, mem_range] at ha hb hab
    have hmod : x % S.mult = y % S.mult := by
      have := congrArg (· % S.mult) hab
      simpa [Nat.add_mul_mod_self_right] using this
    have hxy := IsAp.inj ha.1 hb.1 hmod
    subst hxy
    have : t * S.mult = u * S.mult := by omega
    have := Nat.eq_of_mul_eq_mul_right S.mult_pos this
    subst this
    rfl

/-- Reduction: it suffices to prove `q |D| ≤ e ∑_{x ≠ 0} d x + ρ`. -/
theorem wilf_of_sum
    (h : S.q * S.decs.card ≤ S.embDim * ∑ x ∈ S.ap.erase 0, S.d x + S.rho) : S.WilfIneq := by
  have h1 := S.sum_d_le
  rw [← add_sum_erase _ _ (S.mem_ap.2 S.isAp_zero)] at h1
  have h2 := S.embDim_add_card_decs
  have h3 := S.q_mul
  have h4 : S.embDim * (S.q + ∑ x ∈ S.ap.erase 0, S.d x) ≤ S.embDim * S.left.card :=
    Nat.mul_le_mul_left _ h1
  rw [← h2, Nat.mul_add] at h3
  rw [Nat.mul_add, Nat.mul_comm S.embDim S.q] at h4
  unfold WilfIneq
  omega

/-- The deficiency of a residue class. -/
noncomputable def df (w : ℕ) : ℕ := if S.mult - S.rho ≤ (w + S.rho) % S.mult then 1 else 0

/-- Superadditivity of column heights up to the deficiency. -/
theorem key_ineq {x y : ℕ} (hx : x < S.cond) (hy : y < S.cond)
    (hw : x + y < S.cond + S.mult) :
    S.q + S.d (x + y) ≤ S.d x + S.d y + S.df (x + y) := by
  have hm := S.mult_pos
  have hq := S.q_mul
  have hr := S.rho_lt
  obtain ⟨hx1, hx2⟩ := S.d_spec x
  obtain ⟨hy1, hy2⟩ := S.d_spec y
  obtain ⟨hw1, hw2⟩ := S.d_spec (x + y)
  set m := S.mult
  set w := x + y with hwdef
  have hdz : S.cond ≤ w → S.d w * m = 0 := fun h => by rw [S.d_eq_zero h, Nat.zero_mul]
  -- a lower bound on `(d x + d y) m`
  have hsum : 2 * S.cond ≤ (S.d x + S.d y) * m + w := by rw [Nat.add_mul]; omega
  by_contra hcon
  by_cases hdef : m - S.rho ≤ (w + S.rho) % m
  · have hdf : S.df w = 1 := by simp only [df]; exact ite_eq_left hdef
    rw [hdf] at hcon
    have h1 : (S.d x + S.d y + 2) * m ≤ (S.q + S.d w) * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h1
    rw [Nat.add_mul] at hsum
    rcases Nat.lt_or_ge w S.cond with h | h
    · omega
    · have := hdz h
      omega
  · have hdf : S.df w = 0 := by simp only [df]; exact ite_eq_right hdef
    rw [hdf] at hcon
    have h1 : (S.d x + S.d y + 1) * m ≤ (S.q + S.d w) * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h1
    rw [Nat.add_mul] at hsum
    -- compute the residue of `w + ρ`
    have hmod : (w + S.rho) % m = w + S.rho + S.d w * m - S.q * m := by
      have hge : S.q * m ≤ w + S.rho + S.d w * m := by omega
      have e1 : (w + S.rho + S.d w * m - S.q * m) % m = (w + S.rho) % m := by
        have a1 : (w + S.rho + S.d w * m - S.q * m + S.q * m) % m
            = (w + S.rho + S.d w * m) % m := by rw [Nat.sub_add_cancel hge]
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at a1
        exact a1
      rw [← e1]
      exact Nat.mod_eq_of_lt (by
        rcases Nat.lt_or_ge w S.cond with h | h
        · omega
        · have := hdz h
          omega)
    omega

/-- Total deficiency over the decomposable Apéry elements is at most `ρ`. -/
theorem sum_df_le : ∑ w ∈ S.decs, S.df w ≤ S.rho := by
  classical
  have hm := S.mult_pos
  have hr := S.rho_lt
  unfold df
  rw [← card_filter]
  have := card_le_card_of_injOn (s := S.decs.filter fun w => S.mult - S.rho ≤ (w + S.rho) % S.mult)
    (t := Ico (S.mult - S.rho) S.mult) (fun w => (w + S.rho) % S.mult)
    (fun w hw => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hw
      simp only [coe_Ico, Set.mem_Ico]
      exact ⟨hw.2, Nat.mod_lt _ hm⟩)
    (fun w hw v hv h => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hw hv
      refine IsAp.inj (S.mem_decs.1 hw.1).1 (S.mem_decs.1 hv.1).1 ?_
      exact Nat.ModEq.add_right_cancel' S.rho h)
  rw [Nat.card_Ico] at this
  omega

variable {S} in
/-- The parts of a decomposable Apéry element are nonzero Apéry elements below `c`. -/
theorem parts {w x y : ℕ} (hw : S.IsAp w) (hx : x ∈ S) (hy : y ∈ S) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (h : x + y = w) : S.IsAp x ∧ S.IsAp y ∧ x < S.cond ∧ y < S.cond := by
  subst h
  have hlt := IsAp.lt S hw
  have h1 := mult_le hx hx0
  have h2 := mult_le hy hy0
  have hm := S.mult_pos
  exact ⟨hw.of_add hx hy, (Nat.add_comm x y ▸ hw).of_add hy hx, by omega, by omega⟩

/-- A choice of decompositions `w = f w + g w` for all `w ∈ D`. -/
structure Decomp where
  f : ℕ → ℕ
  g : ℕ → ℕ
  f_mem : ∀ w ∈ S.decs, f w ∈ S
  g_mem : ∀ w ∈ S.decs, g w ∈ S
  f_ne : ∀ w ∈ S.decs, f w ≠ 0
  g_ne : ∀ w ∈ S.decs, g w ≠ 0
  add : ∀ w ∈ S.decs, f w + g w = w

/-- Summation of `key_ineq` over `D`. -/
theorem Decomp.sum_ineq (C : S.Decomp) :
    S.q * S.decs.card + ∑ w ∈ S.decs, S.d w
      ≤ ∑ w ∈ S.decs, (S.d (C.f w) + S.d (C.g w)) + S.rho := by
  have h : ∀ w ∈ S.decs, S.q + S.d w ≤ (S.d (C.f w) + S.d (C.g w)) + S.df w := by
    intro w hw
    have hap := (S.mem_decs.1 hw).1
    obtain ⟨-, -, h1, h2⟩ := parts hap (C.f_mem w hw) (C.g_mem w hw) (C.f_ne w hw)
      (C.g_ne w hw) (C.add w hw)
    have := S.key_ineq h1 h2 (by rw [C.add w hw]; exact IsAp.lt S hap)
    rwa [C.add w hw] at this
  have h2 := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm] at h2
  have := S.sum_df_le
  omega

open Classical in
/-- **Degree criterion.** Suppose that each `w ∈ D` is written as `f w + g w`. If each nonzero
Apéry element `x` occurs at most `e` times as a summand (at most `e + 1` times if `x ∈ D`),
then Wilf's inequality holds. -/
theorem wilf_of_decomp (C : S.Decomp)
    (hdeg : ∀ x ∈ S.ap.erase 0, (S.decs.filter (C.f · = x)).card + (S.decs.filter (C.g · = x)).card
      ≤ S.embDim + if x ∈ S.decs then 1 else 0) : S.WilfIneq := by
  apply S.wilf_of_sum
  have h1 := C.sum_ineq
  have hmapf : ∀ w ∈ S.decs, C.f w ∈ S.ap.erase 0 := fun w hw => by
    have := parts (S.mem_decs.1 hw).1 (C.f_mem w hw) (C.g_mem w hw) (C.f_ne w hw)
      (C.g_ne w hw) (C.add w hw)
    simp [C.f_ne w hw, this.1]
  have hmapg : ∀ w ∈ S.decs, C.g w ∈ S.ap.erase 0 := fun w hw => by
    have := parts (S.mem_decs.1 hw).1 (C.f_mem w hw) (C.g_mem w hw) (C.f_ne w hw)
      (C.g_ne w hw) (C.add w hw)
    simp [C.g_ne w hw, this.2.1]
  have hfib : ∀ F : ℕ → ℕ, (∀ w ∈ S.decs, F w ∈ S.ap.erase 0) →
      ∑ w ∈ S.decs, S.d (F w) = ∑ x ∈ S.ap.erase 0, (S.decs.filter (F · = x)).card * S.d x := by
    intro F hF
    rw [← sum_fiberwise_of_maps_to hF]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl (g := fun _ => S.d x) (fun w hw => by rw [(mem_filter.1 hw).2]), sum_const,
      smul_eq_mul]
  have hsub : S.decs ⊆ S.ap.erase 0 := fun w hw => by
    have := S.mem_decs.1 hw
    simp [this.1, this.2.1]
  have h2 : ∑ x ∈ S.ap.erase 0, (if x ∈ S.decs then 1 else 0) * S.d x = ∑ w ∈ S.decs, S.d w := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hsub]
  have h3 : ∑ w ∈ S.decs, (S.d (C.f w) + S.d (C.g w))
      ≤ S.embDim * ∑ x ∈ S.ap.erase 0, S.d x + ∑ w ∈ S.decs, S.d w := by
    rw [sum_add_distrib, hfib C.f hmapf, hfib C.g hmapg, ← h2, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (hdeg x hx)
  omega

end Wilf.NumSgp
