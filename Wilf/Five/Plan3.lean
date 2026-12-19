module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan3 : Plan where
  kind := 3
  x := fun j => if j = 1 then (815) else if j = 2 then (516) else if j = 3 then (516) else if j = 4 then (516) else if j = 5 then (516) else if j = 6 then (516) else if j = 7 then (375) else if j = 8 then (90) else 0
  mass := 0
  letters := 0
  axes := 1136177
  shift := 1081262
  step := 0
  L := fun s => if s = 1 then (-916968) else if s = 2 then (92163) else 0
  P := fun s => if s = 2 then (115876) else 0
  Z := fun s j => if s = 2 then (if j = 1 then (734994) else if j = 2 then (345874) else if j = 3 then (1155) else 0) else if s = 3 then (if j = 1 then (253739) else if j = 2 then (235454) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨-579869, 0, 0, 0⟩) else if q = 2 then (⟨170131, 0, 0, 0⟩) else if q = 3 then (⟨246346, 103785, 0, 0⟩) else if q = 4 then (⟨350131, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 2 then (⟨-1180507, 0, 0, 0⟩) else if q = 3 then (⟨-433568, 0, 0, 0⟩) else if q = 7 then (⟨-207478, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 2 then (⟨0, 527599, 0, 0⟩) else if q = 3 then (⟨0, 0, 562356, 185489⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨649754, 0, 0, 0⟩) else if q = 3 then (⟨127410, 0, 60405, 0⟩) else if q = 5 then (⟨7542, 0, 0, 11771⟩) else if q = 7 then (⟨51725, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨-261077, 140893, 0, 0⟩) else if q = 4 then (⟨267089, 85471, 0, 0⟩) else if q = 5 then (⟨143523, 150277, 0, 0⟩) else if q = 6 then (⟨0, 131548, 0, 48714⟩) else if q = 7 then (⟨-31717, 116564, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => if s = 1 then ((if r = 0 then (-1737610) else if r = 1 then (-268363) else if r = 3 then (-1611869) else 0) + (if 2 ≤ h then 2000000 else 0)) else if s = 2 then ((-1277627) + (if r = 0 then 0 else if r = 1 then 196884 else 0)) else 0
  target := -3809429

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin3 : plan3.Margin := by decide +kernel

theorem checked3 : checked plan3 = true := by decide +kernel

end Wilf.Five
