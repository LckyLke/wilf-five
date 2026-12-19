module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan4 : Plan where
  kind := 4
  x := fun j => if j = 1 then (803) else if j = 2 then (552) else if j = 3 then (524) else if j = 4 then (524) else if j = 5 then (524) else if j = 6 then (524) else if j = 7 then (389) else if j = 8 then (19) else 0
  mass := 0
  letters := 2043301
  axes := 189649
  shift := 1671900
  step := 0
  L := fun s => if s = 1 then (-800849) else if s = 2 then (189998) else 0
  P := fun s => if s = 2 then (109043) else 0
  Z := fun s j => if s = 2 then (if j = 1 then (784576) else if j = 2 then (522221) else if j = 3 then (283331) else 0) else if s = 3 then (if j = 1 then (346894) else if j = 2 then (107064) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨-167247, 0, 0, 0⟩) else if q = 2 then (⟨-1204242, 1814994, 0, 0⟩) else if q = 3 then (⟨-205297, 854050, 0, 0⟩) else if q = 4 then (⟨-971970, 1352568, 0, 0⟩) else if q = 6 then (⟨0, 648753, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 2 then (⟨-476930, 0, 2185, 0⟩) else if q = 3 then (⟨-1580388, 0, 0, 0⟩) else if q = 4 then (⟨-531200, 188344, 0, 0⟩) else if q = 6 then (⟨-410510, 0, 0, 0⟩) else if q = 7 then (⟨-718676, 736850, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 2 then (⟨0, 430848, 25950, 0⟩) else if q = 3 then (⟨288695, 0, 0, 0⟩) else if q = 5 then (⟨-123119, 0, 0, 0⟩) else if q = 6 then (⟨-16056, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨85745, 0, 0, 0⟩) else if q = 3 then (⟨510557, 0, 143334, 0⟩) else if q = 4 then (⟨49909, 0, 0, 0⟩) else if q = 5 then (⟨-54521, 0, 0, 0⟩) else if q = 6 then (⟨0, 86134, 0, 0⟩) else if q = 7 then (⟨-18174, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨-37285, 172862, 0, 0⟩) else if q = 4 then (⟨0, 102784, 178895, 0⟩) else if q = 5 then (⟨0, 171767, 99701, 0⟩) else if q = 6 then (⟨0, 93115, 0, 0⟩) else if q = 7 then (⟨-13383, 0, 29979, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => if s = 1 then ((if r = 1 then (-2210548) else if r = 2 then (-1579298) else if r = 3 then (-3258548) else 0) + (if 2 ≤ h then 0 else 0)) else if s = 2 then ((-1579298) + (if r = 0 then 0 else if r = 1 then (-580196) else 0)) else 0
  target := -11216376

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin4 : plan4.Margin := by decide +kernel

theorem checked4 : checked plan4 = true := by decide +kernel

end Wilf.Five
