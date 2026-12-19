module

public import Wilf.Eliahou

/-!
# The theorem `m ≤ 3e ⟹ c ≤ e |L|`
-/

@[expose] public section

open Finset

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- The star lemma. Suppose that each decomposition of each `w ∈ D` uses a fixed `z`, with the
possible exception of `w = y₀ + y₀`. Then Wilf's inequality holds. -/
theorem wilf_of_star (he : 4 ≤ S.embDim) (hq : 3 ≤ S.q) {z y₀ : ℕ} (hz0 : z ≠ 0) (hz : z ∈ S)
    (hy₀S : y₀ ∈ S) (hy0ne : y₀ ≠ 0)
    (h : ∀ x y, x ∈ S → y ∈ S → x ≠ 0 → y ≠ 0 → x + y ∈ S.decs →
      x = z ∨ y = z ∨ (x = y₀ ∧ y = y₀)) : S.WilfIneq := by
  classical
  set P := S.prims.erase S.mult with hP
  have hPcard : P.card = S.embDim - 1 := S.card_prims_erase
  set I := P.image (z + ·) with hI
  have hIcard : I.card ≤ S.embDim - 1 := hPcard ▸ card_image_le
  -- Step 1: the shape of `D`
  have hsub : S.decs ⊆ I ∪ {3 * z, 2 * y₀} := by
    intro w hw
    obtain ⟨C, -⟩ := S.exists_decomp
    have hadd := C.add w hw
    have key : ∀ y, y ∈ S → y ≠ 0 → z + y = w → w ∈ I ∪ {3 * z, 2 * y₀} := by
      intro y hy hy0 hzy
      have hwD : z + y ∈ S.decs := by rw [hzy]; exact hw
      have hyap := (S.mem_leftAp.1 (S.parts_left hwD hz hy hz0 hy0).2).1
      by_cases hyp : S.IsPrim y
      · refine mem_union_left _ (mem_image.2 ⟨y, ?_, hzy⟩)
        rw [hP, mem_erase, mem_prims]
        exact ⟨hyap.ne_mult, hyp⟩
      · have hyD : y ∈ S.decs := S.mem_decs.2 ⟨hyap, hy0, hyp⟩
        obtain ⟨C', -⟩ := S.exists_decomp
        have hab := C'.add y hyD
        have ha := C'.f_mem y hyD
        have hb := C'.g_mem y hyD
        have ha0 := C'.f_ne y hyD
        have hb0 := C'.g_ne y hyD
        generalize C'.f y = a at *
        generalize C'.g y = b at *
        have h1 := h a (z + b) ha (add_mem hz hb) ha0 (by omega)
          (by have : a + (z + b) = w := by omega
              rw [this]; exact hw)
        have h2 := h b (z + a) hb (add_mem hz ha) hb0 (by omega)
          (by have : b + (z + a) = w := by omega
              rw [this]; exact hw)
        -- `z` is one of the parts of `y`
        obtain ⟨r, hr, hr0, hrw⟩ : ∃ r, r ∈ S ∧ r ≠ 0 ∧ z + r = y := by
          by_cases haz : a = z
          · exact ⟨b, hb, hb0, by omega⟩
          · exact ⟨a, ha, ha0, by omega⟩
        have h3 := h (z + z) r (add_mem hz hz) hr (by omega) hr0
          (by have : z + z + r = w := by omega
              rw [this]; exact hw)
        simp only [mem_union, mem_insert, mem_singleton]
        right
        omega
    rcases h _ _ (C.f_mem w hw) (C.g_mem w hw) (C.f_ne w hw) (C.g_ne w hw)
      (by rw [hadd]; exact hw) with h1 | h1 | h1
    · exact key _ (C.g_mem w hw) (C.g_ne w hw) (by omega)
    · exact key _ (C.f_mem w hw) (C.f_ne w hw) (by omega)
    · simp only [mem_union, mem_insert, mem_singleton]
      right; right; omega
  have hDcard := S.embDim_add_card_decs
  have hUcard : (I ∪ {3 * z, 2 * y₀}).card ≤ I.card + 2 :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_le_two _)
  have hle := card_le_card hsub
  -- Step 2: only `|D| = e + 1` remains
  by_cases hsmall : S.decs.card ≤ S.embDim
  · exact S.wilf_of_mult_le (by omega)
  have hDeq : S.decs.card = S.embDim + 1 := by omega
  have hEq : S.decs = I ∪ {3 * z, 2 * y₀} := eq_of_subset_of_card_le hsub (by omega)
  have hzp : ∀ p ∈ P, z + p ∈ S.decs := fun p hp => by
    rw [hEq]; exact mem_union_left _ (mem_image_of_mem _ hp)
  have h3z : z + (z + z) ∈ S.decs := by
    rw [hEq]; refine mem_union_right _ ?_
    simp only [mem_insert, mem_singleton]; left; omega
  have h2y : y₀ + y₀ ∈ S.decs := by
    rw [hEq]; refine mem_union_right _ ?_
    simp only [mem_insert, mem_singleton]; right; omega
  have h2yI : 2 * y₀ ∉ I := by
    intro hmem
    have : I ∪ {3 * z, 2 * y₀} ⊆ I ∪ {3 * z} := by
      intro t ht
      simp only [mem_union, mem_insert, mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht
      · exact Or.inl ht
      · exact Or.inr ht
      · exact Or.inl (ht ▸ hmem)
    have h1 := card_le_card this
    have h2 : (I ∪ {3 * z}).card ≤ I.card + 1 :=
      (card_union_le _ _).trans (by rw [card_singleton])
    rw [← hEq] at h1
    omega
  have hprim : ∀ p ∈ P, S.IsPrim p := fun p hp => S.mem_prims.1 (mem_of_mem_erase hp)
  have hzA : z ∈ S.leftAp := (S.parts_left h3z hz (add_mem hz hz) hz0 (by omega)).1
  have hzzA : z + z ∈ S.leftAp := (S.parts_left h3z hz (add_mem hz hz) hz0 (by omega)).2
  have hpA : ∀ p ∈ P, p ∈ S.leftAp := fun p hp =>
    (S.parts_left (hzp p hp) hz (hprim p hp).1 hz0 (hprim p hp).2.1).2
  have hyA : y₀ ∈ S.leftAp := (S.parts_left h2y hy₀S hy₀S hy0ne hy0ne).1
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := two_lt_card.1 (by omega : 2 < P.card)
  -- `y₀ ≠ z`
  have hyz : y₀ ≠ z := by
    rintro rfl
    by_cases hzpr : S.IsPrim y₀
    · apply h2yI
      refine mem_image.2 ⟨y₀, ?_, by omega⟩
      rw [hP, mem_erase, mem_prims]
      exact ⟨(S.mem_leftAp.1 hyA).1.ne_mult, hzpr⟩
    · have hyD : y₀ ∈ S.decs := S.mem_decs.2 ⟨(S.mem_leftAp.1 hyA).1, hy0ne, hzpr⟩
      obtain ⟨C', -⟩ := S.exists_decomp
      have hab := C'.add _ hyD
      have ha := C'.f_mem _ hyD
      have hb := C'.g_mem _ hyD
      have ha0 := C'.f_ne _ hyD
      have hb0 := C'.g_ne _ hyD
      generalize C'.f y₀ = a at *
      generalize C'.g y₀ = b at *
      have hkey : ∀ p ∈ P, b + p = y₀ := by
        intro p hp
        have := h a (b + p) ha (add_mem hb (hprim p hp).1) ha0 (by omega)
          (by have e : a + (b + p) = y₀ + p := by omega
              rw [e]; exact hzp p hp)
        omega
      have := hkey p₁ hp₁
      have := hkey p₂ hp₂
      omega
  -- the final count: an edge `{u, v}`, the loop `y₀`, and a fourth element `t`
  have finish : ∀ u v t, u ∈ S.leftAp → v ∈ S.leftAp → t ∈ S.leftAp → u + v ∈ S.decs →
      u ≠ v → u ≠ y₀ → u ≠ t → v ≠ y₀ → v ≠ t → y₀ ≠ t → S.WilfIneq := by
    intro u v t hu hv ht huv e1 e2 e3 e4 e5 e6
    obtain ⟨hua, hu0, -⟩ := S.mem_leftAp.1 hu
    obtain ⟨hva, hv0, -⟩ := S.mem_leftAp.1 hv
    have k1 := S.key_ineq' huv hua.1 hva.1 hu0 hv0
    have k2 := S.key_ineq' h2y hy₀S hy₀S hy0ne hy0ne
    have k3 := S.df_le_one (u + v)
    have k4 := S.df_le_one (y₀ + y₀)
    have k5 := S.d_pos (S.mem_leftAp.1 ht).2.2
    have hsub4 : ({u, v, y₀, t} : Finset ℕ) ⊆ S.leftAp := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hs := sum_le_sum_of_subset (f := S.d) hsub4
    rw [sum_insert (by simp [e1, e2, e3]), sum_insert (by simp [e4, e5]),
      sum_insert (by simp [e6]), sum_singleton] at hs
    have hs' := S.sum_leftAp_le
    apply S.wilf_of_sum
    rw [hDeq]
    have hfin : 3 * S.q ≤ 2 * (∑ x ∈ S.ap.erase 0, S.d x) + 1 := by omega
    generalize ∑ x ∈ S.ap.erase 0, S.d x = T at *
    generalize S.embDim = e at *
    generalize S.q = q at *
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hq
    have := Nat.mul_le_mul_left (4 + e') hfin
    nlinarith [Nat.zero_le (e' * q')]
  by_cases hy2 : y₀ = z + z
  · -- two of the primitives are different from `z`
    have hnp : ∀ p ∈ P, p ≠ y₀ := by
      intro p hp hpy
      rcases (hprim p hp).2.2 z z hz hz (by omega) with e | e <;> exact hz0 e
    obtain ⟨a, ha, b, hb, hab, haz, hbz⟩ : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ a ≠ z ∧ b ≠ z := by
      by_cases e1 : p₁ = z
      · exact ⟨p₂, hp₂, p₃, hp₃, h23, by omega, by omega⟩
      · by_cases e2 : p₂ = z
        · exact ⟨p₁, hp₁, p₃, hp₃, h13, e1, by omega⟩
        · exact ⟨p₁, hp₁, p₂, hp₂, h12, e1, e2⟩
    exact finish z a b hzA (hpA a ha) (hpA b hb) (hzp a ha) haz.symm hyz.symm hbz.symm
      (hnp a ha) hab (hnp b hb).symm
  · have hnp : ∀ p ∈ P, p ≠ z + z := by
      intro p hp hpy
      rcases (hprim p hp).2.2 z z hz hz (by omega) with e | e <;> exact hz0 e
    obtain ⟨a, ha, haz, hay⟩ : ∃ a ∈ P, a ≠ z ∧ a ≠ y₀ := by
      by_cases e1 : p₁ ≠ z ∧ p₁ ≠ y₀
      · exact ⟨p₁, hp₁, e1⟩
      · by_cases e2 : p₂ ≠ z ∧ p₂ ≠ y₀
        · exact ⟨p₂, hp₂, e2⟩
        · exact ⟨p₃, hp₃, by omega, by omega⟩
    exact finish z (z + z) a hzA hzzA (hpA a ha) h3z (by omega) hyz.symm haz.symm
      (fun e => hy2 e.symm) (hnp a ha).symm hay.symm

/-- Extraction of the four largest column heights. -/
theorem exists_top_four (d : ℕ → ℕ) {A : Finset ℕ} (hA : 5 ≤ A.card) :
    ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A, ∃ x₄ ∈ A, ∃ x₅ ∈ A,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₁ ≠ x₅ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₂ ≠ x₅ ∧ x₃ ≠ x₄ ∧ x₃ ≠ x₅ ∧
      x₄ ≠ x₅ ∧ d x₂ ≤ d x₁ ∧ d x₃ ≤ d x₂ ∧ d x₄ ≤ d x₃ ∧
      (∀ y ∈ A, y ≠ x₁ → d y ≤ d x₂) ∧ (∀ y ∈ A, y ≠ x₁ → y ≠ x₂ → d y ≤ d x₃) ∧
      (∀ y ∈ A, y ≠ x₁ → y ≠ x₂ → y ≠ x₃ → d y ≤ d x₄) := by
  obtain ⟨x₁, h₁, m₁⟩ := A.exists_max_image d (card_pos.1 (by omega))
  have c₁ : (A.erase x₁).card = A.card - 1 := card_erase_of_mem h₁
  obtain ⟨x₂, h₂, m₂⟩ := (A.erase x₁).exists_max_image d (card_pos.1 (by omega))
  have c₂ : ((A.erase x₁).erase x₂).card = (A.erase x₁).card - 1 := card_erase_of_mem h₂
  obtain ⟨x₃, h₃, m₃⟩ := ((A.erase x₁).erase x₂).exists_max_image d (card_pos.1 (by omega))
  have c₃ : (((A.erase x₁).erase x₂).erase x₃).card = ((A.erase x₁).erase x₂).card - 1 :=
    card_erase_of_mem h₃
  obtain ⟨x₄, h₄, m₄⟩ :=
    (((A.erase x₁).erase x₂).erase x₃).exists_max_image d (card_pos.1 (by omega))
  have c₄ : ((((A.erase x₁).erase x₂).erase x₃).erase x₄).card
      = (((A.erase x₁).erase x₂).erase x₃).card - 1 := card_erase_of_mem h₄
  obtain ⟨x₅, h₅⟩ : ((((A.erase x₁).erase x₂).erase x₃).erase x₄).Nonempty :=
    card_pos.1 (by omega)
  simp only [mem_erase] at h₂ h₃ h₄ h₅ m₂ m₃ m₄
  refine ⟨x₁, h₁, x₂, h₂.2, x₃, h₃.2.2, x₄, h₄.2.2.2, x₅, h₅.2.2.2.2, ?_⟩
  refine ⟨h₂.1.symm, h₃.2.1.symm, h₄.2.2.1.symm, h₅.2.2.2.1.symm, h₃.1.symm, h₄.2.1.symm,
    h₅.2.2.1.symm, h₄.1.symm, h₅.2.1.symm, h₅.1.symm, m₁ _ h₂.2, m₂ _ ⟨h₃.2.1, h₃.2.2⟩,
    m₃ _ ⟨h₄.2.1, h₄.2.2.1, h₄.2.2.2⟩, fun y hy e => m₂ y ⟨e, hy⟩,
    fun y hy e e' => m₃ y ⟨e', e, hy⟩, fun y hy e e' e'' => m₄ y ⟨e'', e', e, hy⟩⟩

/-- **Eliahou's theorem**: Wilf's inequality holds if `m ≤ 3e`. -/
theorem wilf_of_mult_le_three_mul (hm : S.mult ≤ 3 * S.embDim) : S.WilfIneq := by
  classical
  rcases Nat.lt_or_ge S.embDim 4 with he3 | he
  · exact S.wilf_of_embDim_le_three (by omega)
  rcases Nat.lt_or_ge (2 * S.mult) S.cond with hc | hc
  swap
  · exact S.wilf_of_cond_le_two_mult hc
  rcases Nat.lt_or_ge S.embDim S.leftAp.card with hA | hA
  swap
  · exact S.wilf_of_card_leftAp_le he hA
  -- `q ≥ 3`
  have hq : 3 ≤ S.q := by
    by_contra hcon
    have h1 : S.q * S.mult ≤ 2 * S.mult := Nat.mul_le_mul_right _ (by omega)
    have h2 := S.q_mul
    omega
  have hD : S.decs.card ≤ 2 * S.embDim := by
    have := S.embDim_add_card_decs
    omega
  have hsumA := S.sum_leftAp_le
  -- the easy case `∑ d ≥ 2q`
  by_cases hbig : 2 * S.q ≤ ∑ x ∈ S.ap.erase 0, S.d x
  · apply S.wilf_of_sum
    have h1 : S.q * S.decs.card ≤ S.q * (2 * S.embDim) := Nat.mul_le_mul_left _ hD
    have h2 : S.embDim * (2 * S.q) ≤ S.embDim * ∑ x ∈ S.ap.erase 0, S.d x :=
      Nat.mul_le_mul_left _ hbig
    have h3 : S.q * (2 * S.embDim) = S.embDim * (2 * S.q) := by ring
    omega
  obtain ⟨x₁, h₁, x₂, h₂, x₃, h₃, x₄, h₄, x₅, h₅, n12, n13, n14, n15, n23, n24, n25, n34, n35,
    n45, d21, d32, d43, m₂, m₃, m₄⟩ := exists_top_four S.d (by omega : 5 ≤ S.leftAp.card)
  have hfive : S.d x₁ + S.d x₂ + S.d x₃ + S.d x₄ + S.d x₅ ≤ ∑ x ∈ S.ap.erase 0, S.d x := by
    have hsub : ({x₁, x₂, x₃, x₄, x₅} : Finset ℕ) ⊆ S.leftAp := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hs := sum_le_sum_of_subset (f := S.d) hsub
    rw [sum_insert (by simp [n12, n13, n14, n15]), sum_insert (by simp [n23, n24, n25]),
      sum_insert (by simp [n34, n35]), sum_insert (by simp [n45]), sum_singleton] at hs
    omega
  have hd5 := S.d_pos (S.mem_leftAp.1 h₅).2.2
  have m₁ : ∀ y ∈ S.leftAp, S.d y ≤ S.d x₁ := by
    intro y hy
    by_cases e : y = x₁
    · rw [e]
    · exact (m₂ y hy e).trans d21
  -- every decomposition has height sum at least `q - 1`
  have hpair : ∀ x y, x ∈ S → y ∈ S → x ≠ 0 → y ≠ 0 → x + y ∈ S.decs →
      S.q ≤ S.d x + S.d y + 1 := by
    intro x y hx hy hx0 hy0 hw
    have k1 := S.key_ineq' hw hx hy hx0 hy0
    have k2 := S.df_le_one (x + y)
    omega
  obtain ⟨C, -⟩ := S.exists_decomp
  have hCpair : ∀ w ∈ S.decs, S.q ≤ S.d (C.f w) + S.d (C.g w) + 1 := fun w hw =>
    hpair _ _ (C.f_mem w hw) (C.g_mem w hw) (C.f_ne w hw) (C.g_ne w hw)
      (by rw [C.add w hw]; exact hw)
  -- Case (ii): all decompositions live on `{x₁, x₂, x₃}`
  by_cases h14 : S.d x₁ + S.d x₄ + 2 ≤ S.q
  · have hin : ∀ y ∈ S.leftAp, ∀ y' ∈ S.leftAp, S.q ≤ S.d y + S.d y' + 1 →
        y ∈ ({x₁, x₂, x₃} : Finset ℕ) := by
      intro y hy y' hy' hyy
      by_contra hcon
      simp only [mem_insert, mem_singleton, not_or] at hcon
      have := m₄ y hy hcon.1 hcon.2.1 hcon.2.2
      have := m₁ y' hy'
      omega
    refine S.wilf_of_parts_in C {x₁, x₂, x₃} ?_ fun w hw => ?_
    · have : ({x₁, x₂, x₃} : Finset ℕ).card ≤ 3 := card_le_three
      omega
    · obtain ⟨a, b⟩ := C.part_left hw
      have := hCpair w hw
      exact ⟨hin _ a _ b this, hin _ b _ a (by omega)⟩
  -- Case (i): star around `x₁`
  by_cases h23 : S.d x₂ + S.d x₃ + 2 ≤ S.q
  · have hx1 := S.mem_leftAp.1 h₁
    have hx2 := S.mem_leftAp.1 h₂
    refine S.wilf_of_star he hq hx1.2.1 hx1.1.1 hx2.1.1 hx2.2.1 (y₀ := x₂) ?_
    intro x y hx hy hx0 hy0 hw
    obtain ⟨hxA, hyA⟩ := S.parts_left hw hx hy hx0 hy0
    have hp := hpair x y hx hy hx0 hy0 hw
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    have e1 := m₂ x hxA c1
    have e2 := m₂ y hyA c2
    by_cases e : x = x₂
    · have := m₃ y hyA c2 (c3 e)
      omega
    · have := m₃ x hxA c1 e
      omega
  -- Case C: `d₁ + d₄ = d₂ + d₃ = q - 1`, so `|D| ≤ 4 + ρ`
  have hN : (S.decs.filter fun w => S.df w = 0).card ≤ 4 := by
    have hsub : (S.decs.filter fun w => S.df w = 0) ⊆ {2 * x₁, x₁ + x₂, x₁ + x₃, 2 * x₂} := by
      intro w hw
      obtain ⟨hwD, hdf⟩ := mem_filter.1 hw
      have hadd := C.add w hwD
      obtain ⟨hf, hg⟩ := C.part_left hwD
      have hk := S.key_ineq' (by rw [hadd]; exact hwD) (C.f_mem w hwD) (C.g_mem w hwD)
        (C.f_ne w hwD) (C.g_ne w hwD)
      rw [hadd, hdf] at hk
      generalize C.f w = x at *
      generalize C.g w = y at *
      have a1 := m₁ x hf
      have a2 := m₁ y hg
      have b1 := m₂ x hf
      have b2 := m₂ y hg
      have c1 := m₃ x hf
      have c2 := m₃ y hg
      have e1 := m₄ x hf
      have e2 := m₄ y hg
      simp only [mem_insert, mem_singleton]
      by_cases f1 : x = x₁ <;> by_cases f2 : y = x₁
      · omega
      · subst f1
        by_cases g1 : y = x₂
        · omega
        · by_cases g2 : y = x₃
          · omega
          · have := e2 f2 g1 g2; omega
      · subst f2
        by_cases g1 : x = x₂
        · omega
        · by_cases g2 : x = x₃
          · omega
          · have := e1 f1 g1 g2; omega
      · have u1 := b1 f1
        have u2 := b2 f2
        by_cases g1 : x = x₂ <;> by_cases g2 : y = x₂
        · omega
        · have := c2 f2 g2; omega
        · have := c1 f1 g1; omega
        · have := c1 f1 g1; omega
    have h4 : ({2 * x₁, x₁ + x₂, x₁ + x₃, 2 * x₂} : Finset ℕ).card ≤ 4 := card_le_four
    exact (card_le_card hsub).trans h4
  have hDrho : S.decs.card ≤ 4 + S.rho := by
    have h1 := card_filter_add_card_filter_not (s := S.decs) (p := fun w => S.df w = 0)
    have h2 : (S.decs.filter fun w => ¬ S.df w = 0).card ≤ S.rho := by
      refine le_trans ?_ S.sum_df_le
      rw [card_filter]
      refine sum_le_sum fun w _ => ?_
      split <;> omega
    omega
  apply S.wilf_of_sum
  have hsum : 2 * S.q ≤ (∑ x ∈ S.ap.erase 0, S.d x) + 1 := by omega
  generalize ∑ x ∈ S.ap.erase 0, S.d x = T at *
  have hmul := Nat.mul_le_mul_left S.embDim hsum
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hD
  have hprod : S.embDim * (2 * S.q) = S.q * S.decs.card + S.q * j := by
    rw [← Nat.mul_add, ← hj]; ring
  have hqj : 3 * j ≤ S.q * j := Nat.mul_le_mul_right _ hq
  rw [Nat.mul_add, hprod, Nat.mul_one] at hmul
  omega

/-- Wilf's inequality holds for each numerical semigroup of multiplicity at most 12. -/
theorem wilf_of_mult_le_twelve (h : S.mult ≤ 12) : S.WilfIneq := by
  rcases Nat.lt_or_ge S.embDim 4 with he | he
  · exact S.wilf_of_embDim_le_three (by omega)
  · exact S.wilf_of_mult_le_three_mul (by omega)

end Wilf.NumSgp
