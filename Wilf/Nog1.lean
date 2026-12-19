module

public import Wilf.StairRed

/-!
# Staircases without a full-support minimal non-member: definitions and plane points
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Wilf.Stair

variable (S : Stair) {i j k : Fin 3}

/-- No minimal non-member of full support. -/
def NoG : Prop := ∀ u : V, (∀ l, Function.update u l 0 ∈ S.T) → u ∈ S.T

/-- `x e_i + e_k ∈ T`. -/
def W (i k : Fin 3) (x : ℕ) : Prop := pt i k x 1 0 ∈ S.T

instance (i k : Fin 3) (x : ℕ) : Decidable (S.W i k x) := by unfold W; infer_instance

variable {S}

theorem NoG.mem (hN : S.NoG) (h : D3 i j k) {x y z : ℕ} (h1 : pt i j x y 0 ∈ S.T)
    (h2 : pt i k x z 0 ∈ S.T) (h3 : pt j k y z 0 ∈ S.T) : pt i j x y z ∈ S.T := by
  refine hN _ fun l => ?_
  rcases h.all l with rfl | rfl | rfl
  · rw [update_i h, pt_ij h, pt_jk h.ij]
    have : pt j k y z 0 = pt j k y z 0 := rfl
    exact h3
  · rw [update_j h, pt_jk h]; exact h2
  · rw [update_k h]; exact h1

variable (S)

theorem W_mono (h : D3 i j k) {x x' : ℕ} (hx : x ≤ x') (hW : S.W i k x') : S.W i k x :=
  S.mono h.jk hW hx le_rfl le_rfl

theorem upd_pt_i (h : D3 i j k) (u : V) (a : ℕ) : Function.update u i a = pt i j a (u j) (u k) := by
  conv_lhs => rw [eq_pt h u]
  exact update_i h _ _ _ a

theorem upd_pt_j (h : D3 i j k) (u : V) (a : ℕ) : Function.update u j a = pt i j (u i) a (u k) := by
  conv_lhs => rw [eq_pt h u]
  exact update_j h _ _ _ a

theorem upd_pt_k (h : D3 i j k) (u : V) (a : ℕ) : Function.update u k a = pt i j (u i) (u j) a := by
  conv_lhs => rw [eq_pt h u]
  exact update_k h _ _ _ a

/-- The end of a line is an end. -/
theorem tv_end (u : V) (l : Fin 3) :
    Function.update (S.tv l u) l (S.tv l u l + 1) ∉ S.T := by
  have h := d3c l
  rw [upd_pt_i h, S.tv_ne h.1.symm, S.tv_ne h.2.1.symm, S.tv_i]
  intro hm
  have := (S.lt_ln h).2 hm
  omega

theorem le_tv {u : V} (hu : u ∈ S.T) (l : Fin 3) : u l ≤ S.tv l u l := (S.tv_mem hu l).2 l

/-- If the next point is not in `T`, the line ends here. -/
theorem tv_self {u : V} {l : Fin 3} (hu : u ∈ S.T) (hn : Function.update u l (u l + 1) ∉ S.T) :
    S.tv l u = u := by
  funext q
  by_cases hq : q = l
  · subst hq
    by_contra hne
    have h1 := S.le_tv hu q
    refine hn (S.down (S.tv_mem hu q).1 (update_le_iff.2 ⟨by omega, fun r hr => ?_⟩))
    rw [S.tv_ne hr]
  · exact S.tv_ne hq u

/-- A maximal element has no successor. -/
theorem mx_succ {t : V} (ht : t ∈ S.mx) (l : Fin 3) : Function.update t l (t l + 1) ∉ S.T := by
  intro hm
  have := (S.mem_mx.1 ht).2 _ hm (le_update_iff.2 ⟨Nat.le_succ _, fun q _ => le_rfl⟩)
  have := congrFun this l
  rw [Function.update_self] at this
  omega

theorem mx_of_succ {t : V} (ht : t ∈ S.T) (hs : ∀ l, Function.update t l (t l + 1) ∉ S.T) :
    t ∈ S.mx := by
  refine S.mem_mx.2 ⟨ht, fun v hv hle => ?_⟩
  funext l
  by_contra hne
  have h1 : t l ≤ v l := hle l
  exact hs l (S.down hv (update_le_iff.2 ⟨by omega, fun q _ => hle q⟩))

/-- The sum of the three heights. -/
def F (u : V) : ℕ := ∑ l, S.ht (S.tv l u)

theorem F_eq (h : D3 i j k) (u : V) :
    S.F u = S.ht (S.tv i u) + S.ht (S.tv j u) + S.ht (S.tv k u) :=
  sum3 h fun l => S.ht (S.tv l u)

theorem ht_tv {u : V} (hu : u ∈ S.T) (l : Fin 3) (hn : S.tv l u ∉ S.mx) : 1 ≤ S.ht (S.tv l u) :=
  S.ht_pos_of_not_mx (S.tv_mem hu l).1 hn

/-- Number of maximal line ends. -/
def gd (u : V) : ℕ := ∑ l, if S.tv l u ∈ S.mx then 1 else 0

theorem gd_eq (h : D3 i j k) (u : V) : S.gd u = (if S.tv i u ∈ S.mx then 1 else 0)
    + (if S.tv j u ∈ S.mx then 1 else 0) + (if S.tv k u ∈ S.mx then 1 else 0) :=
  sum3 h fun l => if S.tv l u ∈ S.mx then 1 else 0

/-- Statement (0). -/
theorem three_le {u : V} (hu : u ∈ S.T) : 3 ≤ S.F u + S.gd u := by
  have key : ∀ l, 1 ≤ S.ht (S.tv l u) + if S.tv l u ∈ S.mx then 1 else 0 := fun l => by
    by_cases hm : S.tv l u ∈ S.mx
    · rw [ite_eq_left hm]; omega
    · rw [ite_eq_right hm]; exact S.ht_tv hu l hm
  rw [S.F_eq (d3c 0), S.gd_eq (d3c 0)]
  have a := key 0
  have b := key (0 + 1)
  have c := key (0 + 2)
  omega

/-- Corners in the plane `k`. -/
def C (k : Fin 3) : Finset V := (S.pl k).filter fun u => u ∈ S.mx

/-- Corners in the plane `k` with `t_i e_i + e_k ∉ T`. -/
def Cc (k i : Fin 3) : Finset V := (S.C k).filter fun t => ¬ S.W i k (t i)

/-- Corners in the plane `k` with `t_i e_i + e_k ∈ T`. -/
def Cn (k i : Fin 3) : Finset V := (S.C k).filter fun t => S.W i k (t i)

theorem card_Cc_add (k i : Fin 3) : (S.Cc k i).card + (S.Cn k i).card = (S.C k).card := by
  unfold Cc Cn
  rw [add_comm]
  exact card_filter_add_card_filter_not _

variable {S}

theorem mem_C {t : V} : t ∈ S.C k ↔ t ∈ S.mx ∧ t k = 0 ∧ ∀ l, l ≠ k → 1 ≤ t l := by
  unfold C pl
  rw [mem_filter, mem_filter]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨(S.mem_mx.1 h1).1, h2⟩, h1⟩

theorem C_mem (h : D3 i j k) {t : V} (ht : t ∈ S.C k) : pt i j (t i) (t j) 0 ∈ S.T := by
  obtain ⟨h1, h2, -⟩ := mem_C.1 ht
  rw [← h2, ← eq_pt h t]
  exact (S.mem_mx.1 h1).1

/-- Corners are free: one of the two coordinates is large. -/
theorem NoG.cover (hN : S.NoG) (h : D3 i j k) {t : V} (ht : t ∈ S.C k) :
    ¬ S.W i k (t i) ∨ ¬ S.W j k (t j) := by
  by_contra hc
  push Not at hc
  have h1 := mem_C.1 ht
  have h2 := hN.mem h (C_mem h ht) hc.1 hc.2
  have h3 := S.mx_succ h1.1 k
  rw [upd_pt_k h, h1.2.1] at h3
  exact h3 h2

/-- Two corners of one plane with the same coordinate are equal. -/
theorem C_inj (h : D3 i j k) {t s : V} (ht : t ∈ S.C k) (hs : s ∈ S.C k) (he : t i = s i) :
    t = s := by
  obtain ⟨t1, t2, -⟩ := mem_C.1 ht
  obtain ⟨s1, s2, -⟩ := mem_C.1 hs
  rcases Nat.le_total (t j) (s j) with hle | hle
  · have : s = t := (S.mem_mx.1 t1).2 s (S.mem_mx.1 s1).1 ((le3 h).2 ⟨he.le, hle, by rw [t2, s2]⟩)
    exact this.symm
  · exact (S.mem_mx.1 s1).2 t (S.mem_mx.1 t1).1 ((le3 h).2 ⟨he.ge, hle, by rw [t2, s2]⟩)

/-- Corners of one plane: larger in one direction, smaller in the other. -/
theorem C_anti (h : D3 i j k) {t s : V} (ht : t ∈ S.C k) (hs : s ∈ S.C k) (he : s i < t i) :
    t j < s j := by
  obtain ⟨t1, t2, -⟩ := mem_C.1 ht
  obtain ⟨s1, s2, -⟩ := mem_C.1 hs
  by_contra hle
  have : t = s := (S.mem_mx.1 s1).2 t (S.mem_mx.1 t1).1
    ((le3 h).2 ⟨he.le, by omega, by rw [t2, s2]⟩)
  rw [this] at he
  omega

variable (S)

/-- Free points of the plane `k`. -/
def Rp (k : Fin 3) : Finset V := (S.pl k).filter fun u => Function.update u k 1 ∉ S.T

/-- Points of the plane `k` that are not free. -/
def Np (k : Fin 3) : Finset V := (S.pl k).filter fun u => Function.update u k 1 ∈ S.T

theorem card_Rp_add (k : Fin 3) : (S.Rp k).card + (S.Np k).card = (S.pl k).card := by
  unfold Rp Np
  rw [add_comm]
  exact card_filter_add_card_filter_not _

variable {S}

theorem C_sub_Rp : S.C k ⊆ S.Rp k := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := mem_C.1 ht
  refine mem_filter.2 ⟨mem_filter.2 ⟨(S.mem_mx.1 h1).1, h2, h3⟩, ?_⟩
  have := S.mx_succ h1 k
  rwa [h2] at this

variable (S)

/-- Adjacent free points: both neighbours are maximal. -/
def Adj (k : Fin 3) : Finset V :=
  (S.Rp k).filter fun u => ∀ l, l ≠ k → Function.update u l (u l + 1) ∈ S.mx

variable {S}

theorem Adj_C (h : D3 i j k) {u : V} (hu : u ∈ S.Adj k) :
    Function.update u i (u i + 1) ∈ S.C k := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hu
  obtain ⟨h3, -⟩ := mem_filter.1 h1
  obtain ⟨-, h4, h5⟩ := mem_filter.1 h3
  refine mem_C.2 ⟨h2 i h.2.1, ?_, fun l hl => ?_⟩
  · rw [Function.update_of_ne h.2.1.symm]; exact h4
  · by_cases hli : l = i
    · subst hli; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hli]; exact h5 l hl

/-- Pointwise bound on the free points of a plane. -/
theorem free_point {u : V} (hu : u ∈ S.Rp k) :
    2 ≤ S.F u + 2 * (if u ∈ S.C k then 1 else 0) + (if u ∈ S.Adj k then 1 else 0) := by
  obtain ⟨hpl, hf⟩ := mem_filter.1 hu
  obtain ⟨huT, h0, h1⟩ := mem_filter.1 hpl
  have h : D3 (k + 1) (k + 2) k := by
    have := d3c k
    exact this.rot
  by_cases hm : u ∈ S.mx
  · rw [ite_eq_left (mem_C.2 ⟨hm, h0, h1⟩)]; omega
  · have hk : S.tv k u = u := S.tv_self huT (by rw [h0]; exact hf)
    have hpos := S.ht_pos_of_not_mx huT hm
    have hF := S.F_eq h u
    rw [hk] at hF
    by_cases ha : S.tv (k + 1) u ∈ S.mx
    · by_cases hb : S.tv (k + 2) u ∈ S.mx
      · by_cases h2 : S.ht u = 1
        · have hadj : u ∈ S.Adj k := by
            refine mem_filter.2 ⟨hu, fun l hl => ?_⟩
            have hlm : S.tv l u ∈ S.mx := by
              rcases h.all l with rfl | rfl | rfl
              · exact ha
              · exact hb
              · exact absurd rfl hl
            have hle := S.le_ht (S.tv_mem huT l).1 (S.tv_mem huT l).2
            have hs : S.tv l u l - u l ≤ ∑ q, (S.tv l u q - u q) :=
              single_le_sum (f := fun q => S.tv l u q - u q) (fun _ _ => Nat.zero_le _) (mem_univ l)
            have h3 := S.le_tv huT l
            have hne : S.tv l u l ≠ u l := by
              intro he
              apply hm
              have : S.tv l u = u := by
                funext q
                by_cases hq : q = l
                · subst hq; exact he
                · exact S.tv_ne hq u
              rw [← this]; exact hlm
            have : Function.update u l (u l + 1) = S.tv l u := by
              funext q
              by_cases hq : q = l
              · subst hq; rw [Function.update_self]; omega
              · rw [Function.update_of_ne hq, S.tv_ne hq]
            rw [this]; exact hlm
          rw [ite_eq_left hadj]; omega
        · omega
      · have := S.ht_tv huT _ hb; omega
    · have := S.ht_tv huT _ ha; omega

/-- Statement (3), sum over the free points. -/
theorem sum_Rp (k : Fin 3) :
    2 * (S.Rp k).card ≤ ∑ u ∈ S.Rp k, S.F u + 2 * (S.C k).card + (S.Adj k).card := by
  classical
  have h1 := sum_le_sum fun u (hu : u ∈ S.Rp k) => free_point hu
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum] at h1
  have a : ∑ u ∈ S.Rp k, (if u ∈ S.C k then 1 else 0) = (S.C k).card := by
    rw [← card_filter]
    congr 1
    ext u
    rw [mem_filter]
    exact ⟨fun hu => hu.2, fun hu => ⟨C_sub_Rp hu, hu⟩⟩
  have b : ∑ u ∈ S.Rp k, (if u ∈ S.Adj k then 1 else 0) = (S.Adj k).card := by
    rw [← card_filter]
    congr 1
    ext u
    rw [mem_filter]
    exact ⟨fun hu => hu.2, fun hu => ⟨(mem_filter.1 hu).1, hu⟩⟩
  rw [a, b] at h1
  omega

/-- An injection that misses the element with the least coordinate. -/
theorem card_shift (h : D3 i j k) (X Y : Finset V)
    (hi : ∀ u ∈ X, Function.update u i (u i + 1) ∈ Y)
    (hj : ∀ u ∈ X, Function.update u j (u j + 1) ∈ Y) : X.card ≤ Y.card - 1 := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
  · simp
  · obtain ⟨y, hy, hmin⟩ := exists_min_image Y (fun v => v i) ⟨_, hi u0 hu0⟩
    have hc : X.card ≤ (Y.erase y).card := by
      refine card_le_card_of_injOn (fun u => Function.update u i (u i + 1)) ?_ ?_
      · intro u hu
        refine mem_coe.2 (mem_erase.2 ⟨fun he => ?_, hi u hu⟩)
        have h1 := hmin _ (hj u hu)
        have h1 : y i ≤ u i := by rwa [Function.update_of_ne h.1] at h1
        have h2 : Function.update u i (u i + 1) i = y i := congrFun he i
        rw [Function.update_self] at h2
        omega
      · intro u _ v _ he
        simp only at he
        funext q
        have := congrFun he q
        by_cases hq : q = i
        · subst hq; rw [Function.update_self, Function.update_self] at this; omega
        · rwa [Function.update_of_ne hq, Function.update_of_ne hq] at this
    rwa [card_erase_of_mem hy] at hc

/-- `adj ≤ |C| - 1`. -/
theorem adj_le_C (h : D3 i j k) : (S.Adj k).card ≤ (S.C k).card - 1 :=
  card_shift h _ _ (fun _ hu => Adj_C h hu) fun _ hu => Adj_C h.ij hu

/-- `adj ≤ (|C_i| - 1) + (|C_j| - 1)`. -/
theorem NoG.adj_le (hN : S.NoG) (h : D3 i j k) :
    (S.Adj k).card ≤ ((S.Cc k i).card - 1) + ((S.Cc k j).card - 1) := by
  classical
  have hsplit : ∀ u ∈ S.Adj k, ¬ S.W i k (u i) ∨ ¬ S.W j k (u j) := by
    intro u hu
    by_contra hc
    push Not at hc
    obtain ⟨h1, -⟩ := mem_filter.1 hu
    obtain ⟨h2, h3⟩ := mem_filter.1 h1
    obtain ⟨h4, h5, -⟩ := mem_filter.1 h2
    apply h3
    rw [upd_pt_k h]
    refine hN.mem h ?_ hc.1 hc.2
    rw [← h5, ← eq_pt h u]; exact h4
  have hcov : S.Adj k ⊆ ((S.Adj k).filter fun u => ¬ S.W i k (u i))
      ∪ ((S.Adj k).filter fun u => ¬ S.W j k (u j)) := by
    intro u hu
    rcases hsplit u hu with h1 | h1
    · exact mem_union_left _ (mem_filter.2 ⟨hu, h1⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hu, h1⟩)
  have hside : ∀ {a b : Fin 3}, D3 a b k →
      ((S.Adj k).filter fun u => ¬ S.W a k (u a)).card ≤ (S.Cc k a).card - 1 := by
    intro a b hab
    refine card_shift hab _ _ (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨Adj_C hab h1, fun hW => h2 ?_⟩
      rw [Function.update_self] at hW
      exact S.W_mono hab (by omega) hW
    · obtain ⟨h1, h2⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨Adj_C hab.ij h1, fun hW => h2 ?_⟩
      rw [Function.update_of_ne hab.1] at hW
      exact hW
  calc (S.Adj k).card ≤ _ := card_le_card hcov
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (hside h) (hside h.ij)

end Wilf.Stair
