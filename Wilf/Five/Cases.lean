module

public import Wilf.Five.Shapes

@[expose] public section
namespace Wilf.Five.Shape
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem batch_false_0 : batch false 0 = true := by decide +kernel
theorem batch_false_1 : batch false 1 = true := by decide +kernel
theorem batch_false_2 : batch false 2 = true := by decide +kernel
theorem batch_false_3 : batch false 3 = true := by decide +kernel
theorem batch_true_0 : batch true 0 = true := by decide +kernel
theorem batch_true_1 : batch true 1 = true := by decide +kernel
theorem batch_true_2 : batch true 2 = true := by decide +kernel
theorem batch_true_3 : batch true 3 = true := by decide +kernel

theorem run_batch (q : Bool) (a : ℕ) (ha : a ≤ 3) : batch q a = true := by
  cases q <;> interval_cases a
  · exact batch_false_0
  · exact batch_false_1
  · exact batch_false_2
  · exact batch_false_3
  · exact batch_true_0
  · exact batch_true_1
  · exact batch_true_2
  · exact batch_true_3

theorem take_both {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  rw [both,Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

theorem finite_check (D : Shape) (ha : D.abc ≤ 3) (hb : D.abd ≤ 3)
    (hc : D.acd ≤ 3) (hd : D.bcd ≤ 3) : D.check = true := by
  have e := run_batch D.full D.abc ha
  unfold batch at e
  have b := of_allTo (of_allTo (of_allTo e _ hb) _ hc) _ hd
  exact take_both (take_both (take_both (take_both (take_both (take_both b
    D.ab) D.ac) D.bc) D.ad) D.bd) D.cd

end Wilf.Five.Shape
