module

public import Mathlib

@[expose] public section
namespace Wilf.R27

open Finset

/-- Distinct marks in an additive group. The set F uses the unshifted
    mark. Each shifted mark uses an absent coordinate, and all other
    coordinates must be legal. Full words can use both kinds of marks. -/
theorem marks {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (T F : Finset (ι → ℕ)) (D : Finset ((ι → ℕ) × ι))
    (w : (ι → ℕ) → G) (p : ι → G)
    (hinj : Set.InjOn w ↑T)
    (hstep : ∀ y i, w (Function.update y i (y i+1)) = w y + p i)
    (hF : ∀ y ∈ F, y ∈ T ∧ ∀ i, Function.update y i (y i+1) ∈ T)
    (hD : ∀ z ∈ D, z.1 ∈ T ∧ z.1 z.2 = 0 ∧
        ∀ i, i ≠ z.2 → Function.update z.1 i (z.1 i+1) ∈ T) :
    F.card + D.card ≤ Fintype.card G := by
  classical
  let f := fun z : (ι → ℕ) × ι => w z.1 - p z.2
  have hw : Set.InjOn w ↑F :=
    fun x hx y hy => hinj (hF x hx).1 (hF y hy).1
  have hf : Set.InjOn f ↑D := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    change w x - p i = w y - p j at he
    obtain ⟨hxT,hx0,hx'⟩ := hD _ hx
    obtain ⟨hyT,_,hy'⟩ := hD _ hy
    by_cases h : i = j
    · subst j
      exact Prod.ext (hinj hxT hyT (by simpa using he)) rfl
    have hu : Function.update x j (x j+1) = Function.update y i (y i+1) := by
      apply hinj (hx' j (Ne.symm h)) (hy' i h)
      rw [hstep, hstep]
      exact sub_eq_sub_iff_add_eq_add.mp he
    have hi := congrFun hu i
    rw [Function.update_of_ne h,Function.update_self] at hi
    change x i = 0 at hx0
    omega
  have dis : Disjoint (F.image w) (D.image f) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨y,i⟩,hy,he⟩ := mem_image.mp hb
    obtain ⟨hyT,hy0,_⟩ := hD _ hy
    have hu : Function.update x i (x i+1) = y := by
      apply hinj ((hF x hx).2 i) hyT
      rw [hstep]
      exact eq_sub_iff_add_eq.mp (show w x = w y - p i from he.symm)
    have hi := congrFun hu i
    rw [Function.update_self] at hi
    change y i = 0 at hy0
    omega
  have h := card_le_univ (F.image w ∪ D.image f)
  rwa [card_union_of_disjoint dis,card_image_of_injOn hw,card_image_of_injOn hf] at h

end Wilf.R27
