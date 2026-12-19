module

public import Wilf.Bridge
public import Wilf.Structure

/-!
# Reflections and minimal non-members
-/

@[expose] public section

open Finset

namespace Wilf

namespace NumSgp

variable (S : NumSgp)

open Classical in
theorem update_le {u : S.Gen → ℕ} {j : S.Gen} {a : ℕ} (ha : a ≤ u j) :
    Function.update u j a ≤ u := by
  intro k
  by_cases hk : k = j
  · subst hk; simpa using ha
  · simp [Function.update_of_ne hk]

end NumSgp
end Wilf

namespace Wilf.NumSgp

variable (S : NumSgp)

/-- Below each non-member of the canonical set there is a minimal one. -/
theorem exists_minNon (v : S.Gen → ℕ) (hv : ¬ S.Can v) : ∃ g, g ≤ v ∧ S.MinNon g := by
  classical
  induction hn : ∑ i, v i using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hmin : S.MinNon v
    · exact ⟨v, le_refl v, hmin⟩
    · have : ∃ i, v i ≠ 0 ∧ ¬ S.Can (S.pred v i) := by
        by_contra hcon
        push Not at hcon
        exact hmin ⟨hv, fun i hi => hcon i hi⟩
      obtain ⟨i, hi, hni⟩ := this
      have hle : S.pred v i ≤ v := S.update_le (by omega)
      have hlt : ∑ x, S.pred v i x < ∑ x, v x := by
        refine sum_lt_sum (fun x _ => hle x) ⟨i, mem_univ i, ?_⟩
        unfold pred
        rw [Function.update_self]
        omega
      obtain ⟨g, hg1, hg2⟩ := ih _ (by rw [← hn]; exact hlt) (S.pred v i) hni rfl
      exact ⟨g, hg1.trans hle, hg2⟩

end Wilf.NumSgp
