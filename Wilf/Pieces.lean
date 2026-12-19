module

public import Wilf.Key

/-!
# Exact reflection on lines
-/

@[expose] public section

open Finset

namespace Wilf

section ReflectEq

variable {ι : Type*} [DecidableEq ι]

/-- **Exact reflection.** `A` is on each `j`-line an interval `[ℓ u, J u]`, where `ℓ` and `J`
are constant on the lines. Then `∑ (u j - ℓ u) = ∑ (J u - u j)`. -/
theorem sum_reflect_eq (A : Finset (ι → ℕ)) (j : ι) (ℓ J : (ι → ℕ) → ℕ)
    (hℓ : ∀ u a, ℓ (Function.update u j a) = ℓ u) (hJ : ∀ u a, J (Function.update u j a) = J u)
    (hlo : ∀ u ∈ A, ℓ u ≤ u j) (hhi : ∀ u ∈ A, u j ≤ J u)
    (hmem : ∀ u ∈ A, ∀ a, ℓ u ≤ a → a ≤ J u → Function.update u j a ∈ A) :
    ∑ u ∈ A, (u j - ℓ u) = ∑ u ∈ A, (J u - u j) := by
  let R : (ι → ℕ) → (ι → ℕ) := fun u => Function.update u j (ℓ u + J u - u j)
  have hR : ∀ u ∈ A, R u ∈ A := fun u hu => by
    have h1 := hlo u hu
    have h2 := hhi u hu
    exact hmem u hu _ (by omega) (by omega)
  have hRR : ∀ u ∈ A, R (R u) = u := fun u hu => by
    have h1 := hlo u hu
    have h2 := hhi u hu
    simp only [R, hℓ, hJ, Function.update_self, Function.update_idem]
    have : ℓ u + J u - (ℓ u + J u - u j) = u j := by omega
    rw [this, Function.update_eq_self]
  refine sum_nbij' R R hR hR hRR hRR fun u hu => ?_
  have h1 := hlo u hu
  have h2 := hhi u hu
  simp only [R, hJ, Function.update_self]
  omega

end ReflectEq

namespace NumSgp

variable (S : NumSgp)

theorem gen_pos (i : S.Gen) : 0 < i.1 := Nat.pos_of_ne_zero (S.gen_prim i).2.1

end NumSgp
end Wilf
