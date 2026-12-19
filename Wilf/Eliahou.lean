module

public import Wilf.Weak

/-!
# Wilf's inequality for `m ≤ 3e` (theorem of Eliahou, 2020)

The proof here sorts the column heights `d₁ ≥ d₂ ≥ d₃ ≥ d₄` of the left Apéry elements.
If `∑ d < 2q`, then one of three cases holds:
all decompositions live on three elements, or they form a star, or `|D| ≤ 4 + ρ`.
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- The nonzero Apéry elements below the conductor. -/
noncomputable def leftAp : Finset ℕ := (S.ap.erase 0).filter (· < S.cond)

theorem mem_leftAp {x : ℕ} : x ∈ S.leftAp ↔ S.IsAp x ∧ x ≠ 0 ∧ x < S.cond := by
  simp only [leftAp, mem_filter, mem_erase, mem_ap]
  tauto

theorem sum_leftAp_le : ∑ x ∈ S.leftAp, S.d x ≤ ∑ x ∈ S.ap.erase 0, S.d x :=
  sum_le_sum_of_subset (filter_subset _ _)

/-- Parts of a decomposable Apéry element are in `leftAp`. -/
theorem parts_left {x y : ℕ} (hw : x + y ∈ S.decs) (hx : x ∈ S) (hy : y ∈ S) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) : x ∈ S.leftAp ∧ y ∈ S.leftAp := by
  obtain ⟨h1, h2, h3, h4⟩ := parts (S.mem_decs.1 hw).1 hx hy hx0 hy0 rfl
  exact ⟨S.mem_leftAp.2 ⟨h1, hx0, h3⟩, S.mem_leftAp.2 ⟨h2, hy0, h4⟩⟩

theorem Decomp.part_left {S : NumSgp} (C : S.Decomp) {w : ℕ} (hw : w ∈ S.decs) :
    C.f w ∈ S.leftAp ∧ C.g w ∈ S.leftAp :=
  S.parts_left (by rw [C.add w hw]; exact hw) (C.f_mem w hw) (C.g_mem w hw) (C.f_ne w hw)
    (C.g_ne w hw)

theorem key_ineq' {x y : ℕ} (hw : x + y ∈ S.decs) (hx : x ∈ S) (hy : y ∈ S) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) : S.q + S.d (x + y) ≤ S.d x + S.d y + S.df (x + y) := by
  obtain ⟨h1, h2⟩ := S.parts_left hw hx hy hx0 hy0
  exact S.key_ineq (S.mem_leftAp.1 h1).2.2 (S.mem_leftAp.1 h2).2.2
    (IsAp.lt S (S.mem_decs.1 hw).1)

theorem df_le_one (w : ℕ) : S.df w ≤ 1 := by unfold df; split <;> omega

/-- Subadditivity of column heights up to 1. -/
theorem rev_ineq (x y : ℕ) : S.d x + S.d y ≤ S.q + S.d (x + y) + 1 := by
  have hq := S.q_mul
  obtain ⟨-, hx⟩ := S.d_spec x
  obtain ⟨-, hy⟩ := S.d_spec y
  obtain ⟨hw, -⟩ := S.d_spec (x + y)
  by_contra hcon
  have h1 : (S.q + S.d (x + y) + 2) * S.mult ≤ (S.d x + S.d y) * S.mult :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h1
  omega

/-- The degree of `x` in a decomposition. -/
noncomputable def Decomp.deg {S : NumSgp} (C : S.Decomp) (x : ℕ) : ℕ :=
  (S.decs.filter (C.f · = x)).card + (S.decs.filter (C.g · = x)).card

/-- Weighted form of the degree criterion. -/
theorem wilf_of_weighted (C : S.Decomp)
    (h : ∑ x ∈ S.ap.erase 0, C.deg x * S.d x
      ≤ S.embDim * ∑ x ∈ S.ap.erase 0, S.d x + ∑ w ∈ S.decs, S.d w) : S.WilfIneq := by
  apply S.wilf_of_sum
  have h1 := C.sum_ineq
  have hmap : ∀ w ∈ S.decs, C.f w ∈ S.ap.erase 0 ∧ C.g w ∈ S.ap.erase 0 := fun w hw => by
    obtain ⟨a, b⟩ := C.part_left hw
    exact ⟨(mem_filter.1 a).1, (mem_filter.1 b).1⟩
  have hfib : ∀ F : ℕ → ℕ, (∀ w ∈ S.decs, F w ∈ S.ap.erase 0) →
      ∑ w ∈ S.decs, S.d (F w) = ∑ x ∈ S.ap.erase 0, (S.decs.filter (F · = x)).card * S.d x := by
    intro F hF
    rw [← sum_fiberwise_of_maps_to hF]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl (g := fun _ => S.d x) (fun w hw => by rw [(mem_filter.1 hw).2]), sum_const,
      smul_eq_mul]
  have h3 : ∑ w ∈ S.decs, (S.d (C.f w) + S.d (C.g w)) = ∑ x ∈ S.ap.erase 0, C.deg x * S.d x := by
    rw [sum_add_distrib, hfib C.f fun w hw => (hmap w hw).1, hfib C.g fun w hw => (hmap w hw).2,
      ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [Decomp.deg, Nat.add_mul]
  omega

/-- If all partners of `x` lie in `T`, then `deg x ≤ |T| + 1`. -/
theorem Decomp.deg_le_card {S : NumSgp} (C : S.Decomp) (x : ℕ) (T : Finset ℕ)
    (hT : ∀ w ∈ S.decs, (C.f w = x → C.g w ∈ T) ∧ (C.g w = x → C.f w ∈ T)) :
    C.deg x ≤ T.card + 1 := by
  have h1 := C.deg_le x
  have h2 := C.card_users_le x T (by
    intro w hw
    simp only [Decomp.users, mem_filter] at hw
    have hadd := C.add w hw.1
    rcases hw.2 with h | h
    · have : w - x = C.g w := by omega
      rw [this]; exact (hT w hw.1).1 h
    · have : w - x = C.f w := by omega
      rw [this]; exact (hT w hw.1).2 h)
  unfold Decomp.deg
  split at h1 <;> omega

/-- Wilf's inequality holds if all degrees are at most `e`. -/
theorem wilf_of_deg_le (C : S.Decomp) (h : ∀ x ∈ S.ap.erase 0, C.deg x ≤ S.embDim) :
    S.WilfIneq := by
  apply S.wilf_of_weighted C
  rw [mul_sum]
  exact (sum_le_sum fun x hx => Nat.mul_le_mul_right _ (h x hx)).trans (Nat.le_add_right _ _)

/-- Wilf's inequality holds if all decompositions live on a set of at most `e - 1` elements. -/
theorem wilf_of_parts_in (C : S.Decomp) (T : Finset ℕ) (hT : T.card + 1 ≤ S.embDim)
    (h : ∀ w ∈ S.decs, C.f w ∈ T ∧ C.g w ∈ T) : S.WilfIneq :=
  S.wilf_of_deg_le C fun x _ =>
    (C.deg_le_card x T fun w hw => ⟨fun _ => (h w hw).2, fun _ => (h w hw).1⟩).trans hT

/-- Avoid a decomposable element `y = a + b` as a part, with the exception of `3a = a + 2a`. -/
theorem exists_avoiding {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ C : S.Decomp, ∀ w ∈ S.decs, (C.f w ≠ a + b ∧ C.g w ≠ a + b) ∨
      (a = b ∧ C.f w = a ∧ C.g w = a + b) := by
  have h : ∀ w ∈ S.decs, ∃ f g, f ∈ S ∧ g ∈ S ∧ f ≠ 0 ∧ g ≠ 0 ∧ f + g = w ∧
      ((f ≠ a + b ∧ g ≠ a + b) ∨ (a = b ∧ f = a ∧ g = a + b)) := by
    intro w hw
    obtain ⟨C, -⟩ := S.exists_decomp
    have hadd := C.add w hw
    have hf := C.f_mem w hw
    have hg := C.g_mem w hw
    have hf0 := C.f_ne w hw
    have hg0 := C.g_ne w hw
    -- treat `w = (a + b) + u`
    have main : ∀ u, u ∈ S → u ≠ 0 → (a + b) + u = w → ∃ f g, f ∈ S ∧ g ∈ S ∧ f ≠ 0 ∧ g ≠ 0 ∧
        f + g = w ∧ ((f ≠ a + b ∧ g ≠ a + b) ∨ (a = b ∧ f = a ∧ g = a + b)) := by
      intro u hu hu0 huw
      by_cases hua : u = a
      · by_cases hab : a = b
        · exact ⟨a, a + b, ha, add_mem ha hb, ha0, by omega, by omega, Or.inr ⟨hab, rfl, rfl⟩⟩
        · exact ⟨a + a, b, add_mem ha ha, hb, by omega, hb0, by omega,
            Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨a, b + u, ha, add_mem hb hu, ha0, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    by_cases h1 : C.f w = a + b
    · exact main _ hg hg0 (by omega)
    · by_cases h2 : C.g w = a + b
      · exact main _ hf hf0 (by omega)
      · exact ⟨_, _, hf, hg, hf0, hg0, hadd, Or.inl ⟨h1, h2⟩⟩
  choose! f g h1 h2 h3 h4 h5 h6 using h
  exact ⟨⟨f, g, h1, h2, h3, h4, h5⟩, h6⟩

/-- **Wilf's inequality holds if there are at most `e` nonzero left Apéry elements** (`e ≥ 4`). -/
theorem wilf_of_card_leftAp_le (he : 4 ≤ S.embDim) (hA : S.leftAp.card ≤ S.embDim) :
    S.WilfIneq := by
  classical
  rcases Nat.lt_or_ge S.leftAp.card S.embDim with hlt | hge
  · obtain ⟨C, -⟩ := S.exists_decomp
    exact S.wilf_of_parts_in C S.leftAp hlt fun w hw => C.part_left hw
  · -- a decomposable element `y = a + b` of `leftAp`
    have hex : ∃ y ∈ S.leftAp, y ∈ S.decs := by
      by_contra hcon
      push Not at hcon
      have hsub : S.leftAp ⊆ S.prims.erase S.mult := by
        intro y hy
        have hy' := S.mem_leftAp.1 hy
        have := hcon y hy
        rw [mem_decs] at this
        push Not at this
        simp only [mem_erase, mem_prims]
        exact ⟨hy'.1.ne_mult, this hy'.1 hy'.2.1⟩
      have := card_le_card hsub
      rw [S.card_prims_erase] at this
      omega
    obtain ⟨y, hyA, hyD⟩ := hex
    obtain ⟨C₀, -⟩ := S.exists_decomp
    obtain ⟨C, hC⟩ := S.exists_avoiding (C₀.f_mem y hyD) (C₀.g_mem y hyD) (C₀.f_ne y hyD)
      (C₀.g_ne y hyD)
    rw [C₀.add y hyD] at hC
    set a := C₀.f y with ha
    have hcardB : (S.leftAp.erase y).card + 1 = S.embDim := by
      rw [card_erase_of_mem hyA]; omega
    by_cases hall : ∀ w ∈ S.decs, C.f w ≠ y ∧ C.g w ≠ y
    · exact S.wilf_of_parts_in C (S.leftAp.erase y) hcardB.le fun w hw =>
        ⟨mem_erase.2 ⟨(hall w hw).1, (C.part_left hw).1⟩,
          mem_erase.2 ⟨(hall w hw).2, (C.part_left hw).2⟩⟩
    · push Not at hall
      obtain ⟨w₀, hw₀, hbad⟩ := hall
      -- then `y = 2a` and `3a ∈ D`
      obtain ⟨hab, hfa, hgy⟩ : a = C₀.g y ∧ C.f w₀ = a ∧ C.g w₀ = y := by
        rcases hC w₀ hw₀ with h | h
        · exact absurd (hbad h.1) h.2
        · exact h
      have hy2 : a + a = y := by have := C₀.add y hyD; omega
      have ha0 : a ≠ 0 := C₀.f_ne y hyD
      have hay : a ≠ y := by omega
      have h3a : a + y ∈ S.decs := by
        have := C.add w₀ hw₀
        rw [hfa, hgy] at this
        rw [this]; exact hw₀
      have haA : a ∈ S.ap.erase 0 := by
        have := (C.part_left hw₀).1
        rw [hfa] at this
        exact (mem_filter.1 this).1
      have hyA' : y ∈ S.ap.erase 0 := (mem_filter.1 hyA).1
      have hdy := S.d_pos (S.mem_leftAp.1 hyA).2.2
      have hda : S.d a ≤ S.embDim * S.d y := by
        have k1 := S.key_ineq' h3a (C₀.f_mem y hyD) (S.mem_leftAp.1 hyA).1.1 ha0 (by omega)
        have k2 := S.df_le_one (a + y)
        have k3 := S.rev_ineq a a
        rw [hy2] at k3
        have k4 : 4 * S.d y ≤ S.embDim * S.d y := Nat.mul_le_mul_right _ he
        omega
      -- degrees
      have hdegy : C.deg y ≤ 1 := by
        have e1 : S.decs.filter (C.f · = y) = ∅ := by
          rw [filter_eq_empty_iff]
          intro w hw h
          rcases hC w hw with h' | h'
          · exact h'.1 h
          · exact hay (h'.2.1.symm.trans h)
        have e2 : S.decs.filter (C.g · = y) ⊆ {a + y} := by
          intro w hw
          simp only [mem_filter] at hw
          rcases hC w hw.1 with h' | h'
          · exact absurd hw.2 h'.2
          · have := C.add w hw.1
            rw [h'.2.1, h'.2.2] at this
            rw [mem_singleton, this]
        have e3 := card_le_card e2
        rw [card_singleton] at e3
        unfold Decomp.deg
        rw [e1, card_empty]
        omega
      have hdega : C.deg a ≤ S.embDim + 1 := by
        refine (C.deg_le_card a S.leftAp fun w hw => ?_).trans (by omega)
        exact ⟨fun _ => (C.part_left hw).2, fun _ => (C.part_left hw).1⟩
      have hdeg : ∀ x, x ≠ a → x ≠ y → C.deg x ≤ S.embDim := by
        intro x hxa hxy
        refine (C.deg_le_card x (S.leftAp.erase y) fun w hw => ?_).trans hcardB.le
        rcases hC w hw with h' | h'
        · exact ⟨fun _ => mem_erase.2 ⟨h'.2, (C.part_left hw).2⟩,
            fun _ => mem_erase.2 ⟨h'.1, (C.part_left hw).1⟩⟩
        · exact ⟨fun h => absurd (h.symm.trans h'.2.1) hxa,
            fun h => absurd (h.symm.trans h'.2.2) hxy⟩
      apply S.wilf_of_weighted C
      have hpt : ∀ x ∈ S.ap.erase 0, C.deg x * S.d x + (if x = y then (S.embDim - 1) * S.d y else 0)
          ≤ S.embDim * S.d x + (if x = a then S.d a else 0) := by
        intro x _
        by_cases hxa : x = a
        · subst hxa
          rw [ite_eq_right hay, ite_eq_left rfl]
          have := Nat.mul_le_mul_right (S.d a) hdega
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        · by_cases hxy : x = y
          · rw [ite_eq_left hxy, ite_eq_right hxa, hxy]
            have h1 := Nat.mul_le_mul_right (S.d y) hdegy
            have h2 : (1 + (S.embDim - 1)) * S.d y = S.embDim * S.d y := by
              congr 1; omega
            rw [Nat.add_mul] at h2
            omega
          · rw [ite_eq_right hxy, ite_eq_right hxa]
            exact Nat.mul_le_mul_right _ (hdeg x hxa hxy)
      have hsum := sum_le_sum hpt
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', sum_ite_eq', ite_eq_left hyA',
        ite_eq_left haA] at hsum
      have hD : S.d y ≤ ∑ w ∈ S.decs, S.d w := single_le_sum (fun _ _ => Nat.zero_le _) hyD
      have h2 : (S.embDim - 1) * S.d y + S.d y = S.embDim * S.d y := by
        have : S.embDim * S.d y = (S.embDim - 1 + 1) * S.d y := by congr 1; omega
        rw [this, Nat.add_mul, Nat.one_mul]
      omega

end Wilf.NumSgp
