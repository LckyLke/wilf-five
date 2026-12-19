module

public import Wilf.Five.Price

@[expose] public section
namespace Wilf.Five
open R29

theorem of_allTo {n : ℕ} {f : ℕ → Bool} (a : allTo n f = true)
    (i : ℕ) (hi : i ≤ n) : f i = true := by
  induction n with
  | zero => simpa [allTo, show i = 0 by omega] using a
  | succ n ih =>
    rw [allTo, Bool.and_eq_true] at a
    by_cases h : i = n+1
    · exact h.symm ▸ a.1
    · exact ih a.2 (by omega)

theorem readCell {C : Plan} (hc : checked C = true)
    {s l h t r d : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 4) (hl : l ≤ 9)
    (hh : h ≤ 4) (hr : r ≤ 4-s) (he : t+r = 4 ↔ h = 0)
    (ha : allowed C.kind s h l r = true) (hf : feasible s t l d) :
    C.Good ⟨s,h,l,t,r,d⟩ ∧
    (l ≠ 9 ∨ ((t = s ∨ inc C s h t r d 0 = true) ∧ (t = 0 ∨ inc C s h t r d 1 = true))) := by
  unfold feasible at hf
  unfold checked at hc
  have a := of_allTo hc (s-1) (by omega)
  simp only [Nat.sub_add_cancel hs] at a
  have b := of_allTo a (l-s) (by omega)
  rw [Nat.add_sub_of_le hf.2.1] at b
  unfold segment at b
  have e := of_allTo (of_allTo (of_allTo b h hh) t hf.1) r hr
  have hb : (t+r == 4) = (h == 0) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq,he]
  simp only [cell,hb,bne_self_eq_false,ha,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte] at e
  have g : d-(if t = s then l else t) ≤ (if t == 0 || t == s then 0 else l-s) := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    split_ifs <;> omega
  have b' := of_allTo e _ g
  have hd : (if t = s then l else t+(d-(if t = s then l else t))) = d := by
    split_ifs <;> omega
  simp only [hd, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at b'
  exact b'

namespace Plan

def zSlope (C : Plan) (s h j : ℕ) : ℤ :=
  if h = j then -(C.Z s j : ℤ) else 0

theorem layer_change (C : Plan) (s h l t r d δ j : ℕ) :
    C.layer j ⟨s,h,l+1,t,r,d+δ⟩ =
      C.layer j ⟨s,h,l,t,r,d⟩ + C.zSlope s h j := by
  simp only [layer, zVal, zSlope, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  split_ifs <;> ring

def slope (C : Plan) (s h δ : ℕ) : ℤ :=
  (if 3 ≤ s ∧ 0 < h then (δ : ℤ) else 0)*C.step -
   (δ : ℤ)*C.P s + C.zSlope s h 1 + C.zSlope s h 2 + C.zSlope s h 3

theorem cost_change (C : Plan) {s l : ℕ} (hs : s ≤ 4) (hl : 9 ≤ l) (h t r d δ : ℕ) :
    C.cost ⟨s,h,l+1,t,r,d+δ⟩ = C.cost ⟨s,h,l,t,r,d⟩ + C.slope s h δ := by
  have hstep : stepVal s h (d+δ) = stepVal s h d +
      (if 3 ≤ s ∧ 0 < h then (δ : ℤ) else 0) := by
    simp only [stepVal, Nat.cast_add]
    split_ifs <;> ring
  have flow0 : ∀ l' d', 9 ≤ l' → C.flow ⟨s,h,l',t,r,d'⟩ = 0 := by
    intro l' d' h'
    simp [flow,rate,show ¬ l' ≤ 8 by omega,show ¬ l'+1 ≤ 8 by omega]
  simp only [cost, graph, lines, show l+1 ≠ 1 by omega, show l ≠ 1 by omega,
    show l+1 ≠ s by omega, show l ≠ s by omega, ↓reduceIte,
    flow0 _ _ hl, flow0 _ _ (show 9 ≤ l+1 by omega), hstep,
    layer_change, slope, Nat.cast_add]
  ring

theorem credit_mono (C : Plan) {b b' : ℕ} (hb : b ≤ b') :
    C.credit b ≤ C.credit b' := by
  have u : ∀ i, (if i ≤ b then C.x i else 0) ≤ (if i ≤ b' then C.x i else 0) := by
    intro i
    split_ifs <;> omega
  simp only [credit,sum9]
  repeat' first | exact u _ | apply Nat.add_le_add

theorem base_to_long {C : Plan} (hc : checked C = true)
    {s l h t r d : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 4) (hl : 9 ≤ l)
    (hh : h ≤ 4) (hr : r ≤ 4-s) (he : t+r = 4 ↔ h = 0)
    (ha : allowed C.kind s h 9 r = true) (hf : feasible s t l d) :
    C.Good ⟨s,h,l,t,r,d⟩ := by
  let P := fun a b => 9 ≤ a → C.Good ⟨s,h,a,t,r,b⟩
  have hi : ∀ a b δ, feasible s t a b → 9 ≤ a →
      (δ = 0 ∧ t < s ∨ δ = 1 ∧ 0 < t) → P a b → P (a+1) (b+δ) := by
    intro a b δ h0 h9 hδ hp _
    have hd : feasible s t 9 (if t = s then 9 else t) := by
      unfold feasible at *
      split_ifs <;> omega
    obtain ⟨-,h1⟩ := readCell hc hs hs' le_rfl hh hr he ha hd
    have hu := h1.resolve_left (by simp)
    have hinc : inc C s h t r (if t = s then 9 else t) δ = true := by
      rcases hδ with ⟨rfl,z⟩|⟨rfl,z⟩
      · exact hu.1.resolve_left (by omega)
      · exact hu.2.resolve_left (by omega)
    rw [inc, decide_eq_true_eq, cost_change C hs' (show 9 ≤ 9 by decide)] at hinc
    have hb := hp h9
    unfold Good at hb ⊢
    rw [cost_change C hs' h9]
    have hcr := C.credit_mono (show t+r+b ≤ t+r+(b+δ) by omega)
    simp only [limit, Word.b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb ⊢
    push_cast at hinc
    have hcr' : (C.credit (t+r+b) : ℤ) ≤ C.credit (t+r+(b+δ)) := by exact_mod_cast hcr
    linarith only [hcr', hinc, hb]
  apply extend_nine s t P _ _ _ hs' l d hf hl
  · intro a b hb h9 ha'
    have h : a = 9 := by omega
    subst a
    exact (readCell hc hs hs' le_rfl hh hr he ha hb).1
  · intro a b hf h9 ht hp
    exact hi a b 0 hf h9 (Or.inl ⟨rfl,ht⟩) hp
  · intro a b hf h9 ht hp
    exact hi a b 1 hf h9 (Or.inr ⟨rfl,ht⟩) hp

theorem local_good {C : Plan} (hc : checked C = true)
    {s l h t r d : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 4)
    (hh : h ≤ 4) (hr : r ≤ 4-s) (he : t+r = 4 ↔ h = 0)
    (ha : allowed C.kind s h l r = true) (hf : feasible s t l d) :
    C.Good ⟨s,h,l,t,r,d⟩ := by
  by_cases h9 : l ≤ 9
  · exact (readCell hc hs hs' h9 hh hr he ha hf).1
  have hx : allowed C.kind s h 9 r = true := by
    simpa [allowed,show l ≠ s by omega, show l ≠ 1 by omega,
      show (9:ℕ) ≠ s by omega] using ha
  exact base_to_long hc hs hs' (by omega) hh hr he hx hf

end Plan
end Wilf.Five
